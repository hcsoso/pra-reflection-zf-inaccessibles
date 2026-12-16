import TimeTravelZF.TripAgreementOccurrence

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Occurrence
open Rename

/-- The right formula may be renamed independently of the left.
Only the value of the particular free occurrence has to be preserved. -/
def right (op : Program 2) (b : Term n) (ok : Proof Δ (matchesAt s d x y i j))
    (read : Proof Δ (.eq (Env.get y (index j d)) (Env.get t (.binary op (index j d) b)))) :
    Proof Δ (matchesAt s d x t i (renameAt op d b j)) := by
  refine .conjIntro (.impIntro ?_) (.impIntro ?_)
  · have e := Proof.impElim (.conjLeft (PRA.under (upper i d) ok)) assumeEq
    exact (mapThree (underBinders op) e (.refl d) (.refl b)).eqTrans
      (fixedSlot op b assumeEq)
  · have h := Proof.impElim (.conjRight (PRA.under (Internal.lower i d) ok)) assumeEq
    have moved := free op b (Proof.conjLeft h)
    have eq := (PRA.under _ read).eqTrans (mapTwo getDefault (.refl t) (Proof.conjRight moved).symmEq)
    exact .conjIntro (.conjLeft moved) (transport (.refl _) eq (.conjRight h))

def liftedRead (y a i b : Term n) :
    Proof Δ (.eq (Env.get y i) (Env.get (push a y) (.binary liftIndex i b))) := by
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases b Fin.elim0)
  have step : Proof Δ (.eq (.binary liftIndex i b) (.unary .succ i)) :=
    unaryComp .succ (.proj 0) xs (.equation (.proj 0 xs))
  exact (Env.next a y i).symmEq.eqTrans (mapTwo getDefault (.refl _) step.symmEq)

def instantiatedRead (y b i : Term n) :
    Proof Δ (.eq (Env.get (push (Env.get y b) y) i) (Env.get y (.binary instantiateIndex i b))) := by
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    have eq := (Inst.indexEq i b).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans
      (zeroBranch _ _))
    exact (mapTwo getDefault (.refl _) e).eqTrans ((Env.first _ _).eqTrans
      (mapTwo getDefault (.refl _) eq.symmEq))
  · have e : Proof (.eq i (.unary .succ (.unary .pred i)) :: Δ)
        (.eq i (.unary .succ (.unary .pred i))) := assumeEq
    have eq := (Inst.indexEq i b).eqTrans ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans
      (succBranch _ _ _))
    exact (mapTwo getDefault (.refl _) e).eqTrans ((Env.next _ _ _).eqTrans
      (mapTwo getDefault (.refl _) eq.symmEq))

def liftRight (a b : Term n) (ok : Proof Δ (matchesAt s d x y i j)) :
    Proof Δ (matchesAt s d x (push a y) i (renameAt liftIndex d b j)) :=
  right liftIndex b ok (liftedRead _ _ _ _)

def instantiateRight (ok : Proof Δ (matchesAt s d x (push (Env.get y b) y) i j)) :
    Proof Δ (matchesAt s d x y i (renameAt instantiateIndex d b j)) :=
  right instantiateIndex b ok (instantiatedRead _ _ _)
end Occurrence

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
