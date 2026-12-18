import TimeTravelZF.BoundaryCopySlots
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def copiedEdge (right : Proof Δ (covers d r))
    (hx : Proof Δ (slot (combine g d c) x a)) (hz : Proof Δ (slot (combine g d c) z b))
    (high : Proof Δ (Internal.lower z (Travel.size g))) (h : Proof Δ (companion x a b)) :
    Proof Δ (mem (.binary shiftedEdges r (Travel.size g)) (pair x z)) := by
  let k := Travel.size g
  have bz := back hz high
  have key := Proof.conjLeft (uncons (Journey.inclusions (Journey.marker h).2).2)
  have hist := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode bz.2))).eqTrans
    (carried _ _ _).hist
  have ge := (preimage (Grid.changeMem hist.symmEq key)).1
  have ax := back hx ge
  have cmp := pull ((mapThree Lists.companionTest ge ax.2.symmEq bz.2.symmEq).eqTrans h)
  have e := Anchor.shiftMem k (readMark right ax.1 bz.1 cmp)
  exact (mapTwo Lists.member (.refl _) (mapTwo .pairCode ge.symmEq high.symmEq)).eqTrans e

def belowEarlier (lt : Proof Δ (Inputs.inRange g z))
    (pos : Proof Δ (Internal.lower z (.unary .succ x))) : Proof Δ (Inputs.inRange g x) := by
  have le : Proof Δ (Internal.lower (Travel.size g) z) := by
    have q := (addSucc z (.binary .sub (Travel.size g) (.unary .succ z))).eqTrans
      ((succAdd _ _).symmEq.eqTrans lt)
    exact fitOfGap q
  exact
    fitOfGap ((addAssoc (.unary .succ x) (.binary .sub z (.unary .succ x))
      (.binary .sub (Travel.size g) z)).symmEq.eqTrans
        ((mapTwo .add pos (.refl _)).eqTrans le))

def restoredEdge (left : Proof Δ (covers g m))
    (hx : Proof Δ (slot (combine g d c) x a)) (hz : Proof Δ (slot (combine g d c) z b))
    (lt : Proof Δ (Inputs.inRange g z)) (h : Proof Δ (companion x a b)) :
    Proof Δ (mem m (pair x z)) := by
  have bz := front hz lt
  have pos := keyBefore (earlierRead (.conjLeft left) bz) h
  have bound := belowEarlier lt pos
  exact readMark left (front hx bound) bz h

def marksAfter (g m r : Term n) := cat m (.binary shiftedEdges r (Travel.size g))

def combineEdge (left : Proof Δ (covers g m)) (right : Proof Δ (covers d r))
    (hx : Proof Δ (slot (combine g d c) x a)) (hz : Proof Δ (slot (combine g d c) z b))
    (h : Proof Δ (companion x a b)) : Proof Δ (mem (marksAfter g m r) (pair x z)) := by
  let k := Travel.size g
  refine casesOf (P := Internal.lower z k) (Q := upper z k) (Internal.compare z k) ?_ ?_
  · exact Grid.catRight m (copiedEdge (PRA.under _ right) (PRA.under _ hx) (PRA.under _ hz)
      assumeEq (PRA.under _ h))
  · exact Grid.catLeft _ (restoredEdge (PRA.under _ left) (PRA.under _ hx) (PRA.under _ hz)
      (PairRange.strictBound assumeEq) (PRA.under _ h))

def combineCoverage (c : Term n) (left : Proof Δ (covers g m)) (right : Proof Δ (covers d r)) :
    Proof Δ (covers (combine g d c) (marksAfter g m r)) := by
  have early := combineEarly c (.conjLeft left) (.conjLeft right)
  refine build early fun {P Q x z} lt pos => ?_
  have bound := belowEarlier lt pos
  exact .impIntro (combineEdge (PRA.under _ (PRA.under Q (PRA.under P left)))
    (PRA.under _ (PRA.under Q (PRA.under P right)))
    (PRA.under _ (Inputs.available bound)) (PRA.under _ (Inputs.available lt)) assumeEq)
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
