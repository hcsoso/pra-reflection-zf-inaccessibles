import TimeTravelZF.BoundaryTIBatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Witness
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
  {x y z a b : Term n} {A B : Signed.Formula}

open NumericBridge TreeScan Script.Scan Lowering
variable {i : Nat} {T : Signed.Formula}

def issued (xs : List (Term n)) (i : Nat) (A : Signed.Formula) (z : Term n) :=
  Formula.conj (.eq (fst z) (.numeral i)) (supports xs (snd z) A)

def issue (i : Nat) (h : Proof Δ (available xs A)) :
    Proof Δ (.ex (issued (xs.map rise) i A (.var 0))) := by
  refine .exElim h ?_
  let u := Term.binary (n := n+1) .pairCode (.numeral i) (.var 0)
  refine .exIntro u ?_
  let V := issued (xs.map rise) i A (Term.var 0)
  change Proof _ ((V.rename (Fin.cases 0 (fun j => j.succ.succ))).instantiate u)
  let ρ : Fin (n+1) → Fin (n+2) := Fin.cases 0 (fun j : Fin n => j.succ.succ)
  have eq : (V.rename ρ).instantiate u = issued (xs.map rise) i A u := by
    rw [Formula.instantiate,Formula.subst_rename]
    unfold V issued fst snd
    rw [Formula.subst,Formula.subst,substSupports,Term.subst_unary,Term.subst_unary,
      Deduction.Permanent.Merge.Reserve.History.numberSubst]
    have back : (xs.map rise).map (Term.subst (Fin.cases u Term.var ∘ ρ)) = xs.map rise := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t _
      change (t.rename Fin.succ).subst _ = t.rename Fin.succ
      rw [Term.subst_rename,← Term.subst_var (t.rename Fin.succ),Term.subst_rename]
      rfl
    rw [back]
    rfl
  rw [eq]
  exact .conjIntro (pairFields.left _ _)
    (move (pairFields.right (.numeral i) (.var 0)).symmEq (.logical (.premise .zero)))

/-- One reply contains the selected occurrence and all existential
choices needed to supply its argument. -/
def response (xs : List (Term n)) (x : Term n) : Nat → Signed.Formula → Formula (n+1)
  | _, .atom _ => .falsum
  | i, .neg B => issued (xs.map rise) (i+2) B (.var 0)
  | i, .conj B C => .imp (response xs (lhs x) (i+2) B).neg
      (response xs (rhs x) (i+2+(Answers.table B).length) C)
  | i, .ex B => response (lhs x :: xs) (rhs x) (i+2) B

def prepare (A : Signed.Formula) (xs : List (Term n)) (x : Term n) (i : Nat) :
    Proof Δ (.imp (frontier xs x A) (.ex (response xs x i A))) := by
  match A with
  | .atom _ => exact .impIntro (.absurd (.logical (.premise .zero)))
  | .neg B => exact .impIntro (issue (i+2) (produce xs B (.logical (.premise .zero))))
  | .conj B C =>
    exact chooseSide (prepare B xs (lhs x) (i+2))
      (prepare C xs (rhs x) (i+2+(Answers.table B).length))
  | .ex B => exact prepare B (lhs x :: xs) (rhs x) (i+2)
termination_by structural A

end TimeTravelZF.Inaccessible.Induction.Witness
