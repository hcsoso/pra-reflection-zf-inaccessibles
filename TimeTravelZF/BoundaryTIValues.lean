import TimeTravelZF.BoundaryTIFacts
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}

/-- Numerical parameters may be arbitrary expressions in the sending
frame. Only slots used by the arithmetic formula need to agree. -/
def Matches (Δ : List (Formula n)) (w : Term n) (σ : Nat → Num)
    (xs : List (Term n)) (d : Nat) :=
  ∀ i, i < d → Proof Δ (.eq (Eval.interpret (Eval.frame w) (σ i)) (xs.getD i .zero))

def Matches.restrict (h : Matches Δ w σ xs d) {j : Nat} (le : j ≤ d) :
    Matches Δ w σ xs j := fun i lt => h i (Nat.lt_of_lt_of_le lt le)

def Matches.extend (h : Matches Δ w σ xs d) (a : Term n) :
    Matches Δ (Env.extended true w a) (Aux.under σ) (a :: xs) (d+1) := by
  intro i lt
  cases i with
  | zero => exact Eval.readHead w a
  | succ i => exact (Eval.shift w a (σ i)).eqTrans (h i (Nat.lt_of_succ_lt_succ lt))

def expression (t : Signed.Term) (h : Matches Δ w σ xs t.arity) :
    Proof Δ (.eq (Eval.interpret (Eval.frame w) (subTerm σ t)) (NumberTerms.expr xs t)) := by
  match t with
  | .zero => exact .refl _
  | .var i => exact h i (Nat.lt_succ_self _)
  | .succ a => exact mapOne .succ (expression a h)
  | .add a b =>
    exact mapTwo .add (expression a (h.restrict (Nat.le_max_left _ _)))
      (expression b (h.restrict (Nat.le_max_right _ _)))
  | .mul a b =>
    exact mapTwo .mul (expression a (h.restrict (Nat.le_max_left _ _)))
      (expression b (h.restrict (Nat.le_max_right _ _)))
termination_by structural t

def operand (t : Signed.Term) (h : Matches Δ w σ xs t.arity) :
    Proof Δ (.eq (Truth.value w (subTerm σ t)) (NumberTerms.expr xs t)) :=
  (Eval.frameEq w _).eqTrans (expression t h)

end TimeTravelZF.Inaccessible.Induction.NumericBridge
