import TimeTravelZF.TripAgreementSelect

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Rows
open Inputs

def reindex {op : Program 2} (old : Proof Δ (aligned op s g x y))
    (G : Proof Δ (selects h g a)) (X : Proof Δ (selects h x b)) (Y : Proof Δ (selects h y c)) :
    Proof Δ (aligned op s a b c) := by
  have len := Proof.conjLeft G
  refine Inputs.build ((Proof.conjLeft X).eqTrans len.symmEq)
    ((Proof.conjLeft Y).eqTrans len.symmEq) (.impIntro ?_)
  let idx := witness (Inputs.inspect op) (size a) (bundle s a b c)
  have lt : Proof (inRange a idx :: Δ) (inRange h idx) := replaceBound (PRA.under _ len) (.refl _) assumeEq
  have hit := selected (PRA.under _ G) lt
  exact Inputs.change (Inputs.value hit) (Inputs.value (selected (PRA.under _ X) lt))
    (Inputs.value (selected (PRA.under _ Y) lt)) (atRow (PRA.under _ old) (Grid.inside hit))

def reindexBefore (old : Proof Δ (pending s u p v g x y))
    (G : Proof Δ (selects h g a)) (X : Proof Δ (selects h x b)) (Y : Proof Δ (selects h y c)) :
    Proof Δ (pending s u p v a b c) :=
  reindex old G X Y

def reindexAfter (old : Proof Δ (done s g x y))
    (G : Proof Δ (selects h g a)) (X : Proof Δ (selects h x b)) (Y : Proof Δ (selects h y c)) :
    Proof Δ (done s a b c) :=
  reindex old G X Y

def shiftSelection (m : Term n) (ok : Proof Δ (selects h g t)) :
    Proof Δ (selects h (shift g m) (shift t m)) := by
  have len := Proof.conjLeft ok
  have sizeEq := movedSize m len
  refine Inputs.build sizeEq sizeEq (.impIntro ?_)
  let idx := witness (Inputs.inspect lookupTest) (size h) (bundle (shift g m) h (shift t m) (shift t m))
  have lt : Proof (inRange h idx :: Δ) (inRange h idx) := assumeEq
  have e := shifted m (PRA.under _ len) lt
  have hit := (shiftHit m (selected (PRA.under _ ok) lt)).eqTrans (mapOne .succ e)
  exact lookupRow hit

def reindexedReturn (d j z : Term n) (old : Proof Δ (pending s u p v g x y))
    (G : Proof Δ (selects h g a)) (X : Proof Δ (selects h x b)) (Y : Proof Δ (selects h y c)) :
    Proof Δ (done (result s p d u v j z) a b (shift c (width u))) :=
  reindexAfter (deliver d j z old) G X (shiftSelection _ Y)
end Rows

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
