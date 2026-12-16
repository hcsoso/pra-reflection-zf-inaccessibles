import TimeTravelZF.DispatchProgram
import TimeTravelZF.ArithmeticCodes

/-! A control address contains the current instruction, context and the
addresses of its premises. The equation certificates have already been
checked and are never consulted when executing a numerical leaf. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Coding Stopping

def formulaCode : F → Nat
  | .eq i j => node 0 (pair i j)
  | .mem i j => node 1 (pair i j)
  | .prec i j => node 2 (pair i j)
  | .roof i => node 3 i
  | .bank i => node 4 i
  | .row a i => node 5 (pair a.code i)
  | .numEq a b => node 6 (pair a.code b.code)
  | .lt a b => node 7 (pair a.code b.code)
  | .neg A => node 8 (formulaCode A)
  | .conj A B => node 9 (pair (formulaCode A) (formulaCode B))
  | .ex A => node 10 (formulaCode A)
  | .exN A => node 11 (formulaCode A)

def maximum {m : Nat} (x y : Program m) := ifLt x y y x

theorem eval_maximum {m : Nat} (x y : Program m) (ρ : Fin m → Nat) :
    (maximum x y).eval ρ = max (x.eval ρ) (y.eval ρ) := by
  rw [maximum, eval_ifLt]
  split <;> omega

private def gradeStep : Program 2 :=
  let i : Program 2 := .proj 0
  let tag := leftCode.apply₁ (pred.apply₁ i)
  let p := rightCode.apply₁ (pred.apply₁ i)
  let get := fun v => readTable.apply₃ i (.proj 1) v
  ifLt tag (constNat 2 8) (constNat 2 0)
    (ifLt tag (constNat 2 9) (add.apply₂ (get p) (constNat 2 1))
      (ifLt tag (constNat 2 10) (maximum (get (leftCode.apply₁ p)) (get (rightCode.apply₁ p)))
        (get p)))

def gradeCode := course gradeStep

private theorem grade_node (tag p : Nat) :
    gradeCode.eval (Fin.cases (node tag p) Fin.elim0) =
      let get := fun v => gradeCode.eval (Fin.cases v Fin.elim0)
      if tag < 8 then 0 else if tag < 9 then get p + 1
      else if tag < 10 then max (get (unpair p).1) (get (unpair p).2) else get p := by
  have hp := right_lt_node tag p
  have hx := Nat.lt_of_le_of_lt (unpair_fst_le p) hp
  have hy := Nat.lt_of_le_of_lt (unpair_snd_le p) hp
  unfold gradeCode
  rw [eval_course]
  conv => lhs; arg 1; unfold gradeStep
  simp only [eval_maximum, app₁, app₂, app₃, project, first₂, last₂, eval_pred,
    show node tag p - 1 = pair tag p from rfl, eval_leftCode, eval_rightCode,
    unpair_pair, eval_ifLt, eval_constNat, eval_add, eval_readTable gradeStep hp,
    eval_readTable gradeStep hx, eval_readTable gradeStep hy]

theorem eval_gradeCode (A : F) :
    gradeCode.eval (Fin.cases (formulaCode A) Fin.elim0) = sourceGrade A := by
  induction A <;> simp [formulaCode, grade_node, sourceGrade, unpair_pair, *]

def instruction : Tree → Nat
  | .clash A => node 0 (formulaCode A)
  | .keep Δ _ => node 1 (listCode formulaCode Δ)
  | .cut A _ _ => node 2 (formulaCode A)
  | .unpack A B _ => node 3 (pair (formulaCode A) (formulaCode B))
  | .split A B _ _ => node 4 (pair (formulaCode A) (formulaCode B))
  | .doubleNeg A _ => node 5 (formulaCode A)
  | .witness A _ => node 6 (formulaCode A)
  | .instanceAt A i _ => node 7 (pair (formulaCode A) i)
  | .witnessN A _ => node 8 (formulaCode A)
  | .instanceN A t _ => node 9 (pair (formulaCode A) t.code)
  | .trans i j k => node 10 (pair i (pair j k))
  | .edge i j => node 11 (pair i j)
  | .cover i b => node 12 (pair i b)
  | .eqMember i j b => node 13 (pair i (pair j b))
  | .refl i => node 14 i
  | .eqContainer i j a => node 15 (pair i (pair j a))
  | .eqCoord i j k => node 16 (pair i (pair j k))
  | .commonRoof i j => node 17 (pair i j)
  | .insertFailures i b C => node 18 (pair i (pair b C.code))
  | .collection a C => node 19 (pair a C.code)
  | .regular x a => node 20 (pair x a)
  | .bankExists => node 21 0
  | .bankMember b x => node 22 (pair b x)
  | .bankSupply b i => node 23 (pair b i.code)
  | .rowDown x y i => node 24 (pair x (pair y i.code))
  | .rowUp x i j => node 25 (pair x (pair i.code j.code))
  -- Retain both source operands and cache the two context keys.
  | .least P t => node 26 (pair (pair (formulaCode P) t.code)
      (pair (formulaCode (P.instN t)) (formulaCode (leastNumber P).neg)))
  | .calculate a b _ => node 27 (pair a.code b.code)
  | .nonzero a _ => node 28 a.code
  | .rowEq a b x _ => node 29 (pair a.code (pair b.code x))
  | .predCases i => node 30 i.code
  | .makeGap i j => node 31 (pair i.code j.code)
  | .readGap i j => node 32 (pair i.code j.code)

def cell (shape op ctx l r : Nat) := node (pair shape (pair op ctx)) (pair l r)

def address (t : Tree) (Γ : Ctx) : Nat :=
  let mk := fun shape => cell shape (instruction t) (listCode formulaCode Γ)
  match t with
  | .keep Δ l => mk 1 (address l Δ) 0
  | .cut A l r => mk 3 (address l (A :: Γ)) (address r (A.neg :: Γ))
  | .unpack A B l => mk 1 (address l (A :: B :: Γ)) 0
  | .split A B l r => mk 2 (address l (A.neg :: Γ)) (address r (B.neg :: Γ))
  | .doubleNeg A l => mk 1 (address l (A :: Γ)) 0
  | .witness A l => mk 1 (address l (A :: Γ.map F.lift)) 0
  | .witnessN A l => mk 1 (address l (A :: Γ.map F.liftN)) 0
  | .instanceAt A i l => mk 1 (address l ((A.inst i).neg :: Γ)) 0
  | .instanceN A t l => mk 1 (address l ((A.instN t).neg :: Γ)) 0
  | _ => mk 0 0 0

end TimeTravelZF.Aux.Replay.Numeric
