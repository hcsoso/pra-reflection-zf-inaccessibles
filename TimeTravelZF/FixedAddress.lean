import TimeTravelZF.ClosedLeaves

/-! A closed proof address can dwarf its syntax tree. Build a constant
program out of pair and node constructors, using unary constants only
for individual indices and tags. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Quote
open Arithmetic Arithmetic.Program Coding Stopping Lowering

def lit := constNat 2
def mk (a b : Program 2) := pairCode.apply₂ a b

def num : Num → Program 2
  | .var i => fixed 0 (lit i)
  | .zero => fixed 1 (lit 0)
  | .succ t => fixed 2 (num t)
  | .add t u => fixed 3 (mk (num t) (num u))
  | .mul t u => fixed 4 (mk (num t) (num u))

theorem eval_num (t : Num) (ρ : Fin 2 → Nat) : (num t).eval ρ = t.code := by
  induction t <;> simp only [num, fixed, mk, lit, app₂, eval_constNat, eval_nodeCode,
    eval_pairCode, Signed.Term.code, *]

def form : F → Program 2
  | .eq i j => fixed 0 (mk (lit i) (lit j))
  | .mem i j => fixed 1 (mk (lit i) (lit j))
  | .prec i j => fixed 2 (mk (lit i) (lit j))
  | .roof i => fixed 3 (lit i)
  | .bank i => fixed 4 (lit i)
  | .row t i => fixed 5 (mk (num t) (lit i))
  | .numEq a b => fixed 6 (mk (num a) (num b))
  | .lt a b => fixed 7 (mk (num a) (num b))
  | .neg a => fixed 8 (form a)
  | .conj a b => fixed 9 (mk (form a) (form b))
  | .ex a => fixed 10 (form a)
  | .exN a => fixed 11 (form a)

theorem eval_form (A : F) (ρ : Fin 2 → Nat) : (form A).eval ρ = formulaCode A := by
  induction A <;> simp only [form, fixed, mk, lit, app₂, eval_constNat, eval_nodeCode,
    eval_pairCode, eval_num, formulaCode, *]

def contextP : Ctx → Program 2
  | [] => lit 0
  | A :: Γ => nodeCode.apply₂ (form A) (contextP Γ)

theorem eval_contextP (Γ : Ctx) (ρ : Fin 2 → Nat) :
    (contextP Γ).eval ρ = listCode formulaCode Γ := by
  induction Γ <;> simp only [contextP, lit, app₂, eval_constNat, eval_nodeCode, eval_form,
    listCode_nil, listCode_cons, *]

def op : Tree → Program 2
  | .clash A => fixed 0 (form A)
  | .keep Δ _ => fixed 1 (contextP Δ)
  | .cut A _ _ => fixed 2 (form A)
  | .unpack A B _ => fixed 3 (mk (form A) (form B))
  | .split A B _ _ => fixed 4 (mk (form A) (form B))
  | .doubleNeg A _ => fixed 5 (form A)
  | .witness A _ => fixed 6 (form A)
  | .instanceAt A i _ => fixed 7 (mk (form A) (lit i))
  | .witnessN A _ => fixed 8 (form A)
  | .instanceN A t _ => fixed 9 (mk (form A) (num t))
  | .trans i j k => fixed 10 (mk (lit i) (mk (lit j) (lit k)))
  | .edge i j => fixed 11 (mk (lit i) (lit j))
  | .cover i j => fixed 12 (mk (lit i) (lit j))
  | .eqMember i j k => fixed 13 (mk (lit i) (mk (lit j) (lit k)))
  | .refl i => fixed 14 (lit i)
  | .eqContainer i j k => fixed 15 (mk (lit i) (mk (lit j) (lit k)))
  | .eqCoord i j k => fixed 16 (mk (lit i) (mk (lit j) (lit k)))
  | .commonRoof i j => fixed 17 (mk (lit i) (lit j))
  | .insertFailures i j C => fixed 18 (mk (lit i) (mk (lit j) (fixedZF 2 C)))
  | .collection i C => fixed 19 (mk (lit i) (fixedZF 2 C))
  | .regular i j => fixed 20 (mk (lit i) (lit j))
  | .bankExists => fixed 21 (lit 0)
  | .bankMember i j => fixed 22 (mk (lit i) (lit j))
  | .bankSupply i t => fixed 23 (mk (lit i) (num t))
  | .rowDown i j t => fixed 24 (mk (lit i) (mk (lit j) (num t)))
  | .rowUp i t u => fixed 25 (mk (lit i) (mk (num t) (num u)))
  | .least P t => fixed 26 (mk (mk (form P) (num t))
      (mk (form (P.instN t)) (form (leastNumber P).neg)))
  | .calculate a b _ => fixed 27 (mk (num a) (num b))
  | .nonzero a _ => fixed 28 (num a)
  | .rowEq a b x _ => fixed 29 (mk (num a) (mk (num b) (lit x)))
  | .predCases i => fixed 30 (num i)
  | .makeGap i j => fixed 31 (mk (num i) (num j))
  | .readGap i j => fixed 32 (mk (num i) (num j))

theorem eval_op (t : Tree) (ρ : Fin 2 → Nat) : (op t).eval ρ = instruction t := by
  cases t <;> simp only [op, fixed, mk, lit, app₂, eval_constNat, eval_nodeCode, eval_pairCode,
    eval_form, eval_num, eval_fixedZF, eval_contextP, instruction]

def addr (t : Tree) (Γ : Ctx) : Program 2 :=
  let make := fun s => cellP s (op t) (contextP Γ)
  match t with
  | .keep Δ l => make 1 (addr l Δ) (lit 0)
  | .cut A l r => make 3 (addr l (A :: Γ)) (addr r (A.neg :: Γ))
  | .unpack A B l => make 1 (addr l (A :: B :: Γ)) (lit 0)
  | .split A B l r => make 2 (addr l (A.neg :: Γ)) (addr r (B.neg :: Γ))
  | .doubleNeg A l => make 1 (addr l (A :: Γ)) (lit 0)
  | .witness A l => make 1 (addr l (A :: Γ.map F.lift)) (lit 0)
  | .witnessN A l => make 1 (addr l (A :: Γ.map F.liftN)) (lit 0)
  | .instanceAt A i l => make 1 (addr l ((A.inst i).neg :: Γ)) (lit 0)
  | .instanceN A t l => make 1 (addr l ((A.instN t).neg :: Γ)) (lit 0)
  | _ => make 0 (lit 0) (lit 0)

theorem eval_addr (t : Tree) (Γ : Ctx) (ρ : Fin 2 → Nat) :
    (addr t Γ).eval ρ = address t Γ := by
  induction t generalizing Γ <;>
    simp only [addr, address, eval_cellP, eval_op, eval_contextP, lit, eval_constNat, *]

end TimeTravelZF.Aux.Replay.Numeric.Source.Quote
