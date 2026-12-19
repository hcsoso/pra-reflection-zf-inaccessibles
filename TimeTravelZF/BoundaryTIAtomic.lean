import TimeTravelZF.BoundaryTIValues
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}

open TreeScan.Travel.Agreement

def atomCode (σ : Nat → Num) (D : Signed.Atom) : Term n :=
  val (form (ArithTransfer.numericAtom σ D))

def give (h : Matches Δ w σ xs D.arity) (yes : Proof Δ (NumberTerms.atom xs D)) :
    Proof Δ (Truth.holds w (atomCode σ D)) := by
  cases D with
  | eq a b =>
    exact Truth.equation ((operand a (h.restrict (Nat.le_max_left _ _))).eqTrans
      (yes.eqTrans (operand b (h.restrict (Nat.le_max_right _ _))).symmEq))
  | lt a b =>
    exact Truth.less (replaceBound (operand b (h.restrict (Nat.le_max_right _ _))).symmEq
      (mapOne .succ (operand a (h.restrict (Nat.le_max_left _ _))).symmEq)
      (bigger (x := NumberTerms.expr xs b) (y := NumberTerms.expr xs a) yes))

def read (h : Matches Δ w σ xs D.arity) (yes : Proof Δ (Truth.holds w (atomCode σ D))) :
    Proof Δ (NumberTerms.atom xs D) := by
  cases D with
  | eq a b =>
    have eq := Truth.readEq (Truth.change (Truth.closeEq w (subTerm σ a) (subTerm σ b)) yes)
    exact (operand a (h.restrict (Nat.le_max_left _ _))).symmEq.eqTrans
      (eq.eqTrans (operand b (h.restrict (Nat.le_max_right _ _))))
  | lt a b =>
    have lt := Truth.readLt (Truth.change (Truth.closeLt w (subTerm σ a) (subTerm σ b)) yes)
    exact diffLive (replaceBound (operand b (h.restrict (Nat.le_max_right _ _)))
      (mapOne .succ (operand a (h.restrict (Nat.le_max_left _ _)))) lt)

variable {N p s log f c u : Term n}

/-- Only equality after evaluating the two frames is required. -/
def readLinked (h : Matches Δ w σ xs D.arity)
    (tree : Proof Δ (ProofTree.valid N p s log u f x c)) (deep : Proof Δ (Deep.ok c))
    (link : Proof Δ (.eq (Library.Partial.Walk.code u f)
      (Library.Partial.Walk.code w (atomCode σ D)))) :
    Proof Δ (NumberTerms.atom xs D) :=
  read h (Truth.change link (.conjLeft (.conjLeft (Deep.read tree deep))))

def conflict (h : Matches Δ w σ xs D.arity)
    (tree : Proof Δ (ProofTree.valid N p s log u f x c)) (deep : Proof Δ (Deep.ok c))
    (link : Proof Δ (.eq (Library.Partial.Walk.code u f)
      (Library.Partial.Walk.code w (atomCode σ D))))
    (no : Proof Δ (NumberTerms.atom xs D).neg) : Proof Δ .falsum :=
  .impElim no (readLinked h tree deep link)

end TimeTravelZF.Inaccessible.Induction.NumericBridge
