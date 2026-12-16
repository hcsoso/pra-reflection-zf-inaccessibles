import TimeTravelZF.TripAgreementMixedTrigger

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace Mixed
open Joint
open Archive.Links.Cert.Vault.Special.Mixed (boardFor)

def reflexive (ok : Proof Δ (ready s r h x m)) (lt : Proof Δ (inRange m i)) :
    Proof Δ (agrees s (Env.get m i) (Env.get m i)) := by
  have rows := Proof.conjLeft ok
  have sel := Proof.conjRight rows
  have here := replaceBound (Proof.conjLeft sel) (.refl _) lt
  have pos := Inputs.value (Rows.selected sel here)
  have e := Rows.read (Proof.conjLeft rows) here
  have D := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight e)))
  have edge := (mapTwo Lists.member (.refl (graph s))
    (mapTwo .pairCode pos.symmEq (.refl (Env.get m i)))).eqTrans (Proof.conjRight D)
  exact .conjIntro (.conjLeft D) (.conjIntro (.conjLeft D) (.conjIntro edge edge))

def swapped (m i j : Term n) := push (Env.get m j) (push (Env.get m i) .zero)

/-- The caller uses slot one for the left argument and zero for the
right argument. The saved indices may coincide or be far apart. -/
def reversed (ok : Proof Δ (ready s r h x m))
    (l : Proof Δ (inRange m i)) (q : Proof Δ (inRange m j)) :
    Proof Δ (valid (joinCode 1 i j) (joinCode 1 .one .zero) s m (swapped m i j)) := by
  have first := lookupFirst (Δ := Δ) (Env.get m j) (push (Env.get m i) .zero)
  have next := cellSlot ((dropCons (Δ := Δ) .zero (Env.get m j) (push (Env.get m i) .zero)).eqTrans
    (dropZero _))
  exact .conjIntro (pairIntro 1 (by decide)
    (Occurrence.transport (.refl _) (Inputs.value next).symmEq (reflexive ok l))
    (Occurrence.transport (.refl _) (Inputs.value first).symmEq (reflexive ok q)))
    (scopedPair 1 (by decide) l q (Grid.inside next) (Grid.inside first))

def reversedReturn (ok : Proof Δ (ready s r h x m))
    (l : Proof Δ (inRange m i)) (q : Proof Δ (inRange m j)) :
    let out := boardFor s r
    let B := width (Annotation.page r)
    Proof Δ (.conj (agrees out (Env.get x i) (plus B (Env.get m i)))
      (agrees out (Env.get x j) (plus B (Env.get m j)))) := by
  let B := width (Annotation.page r)
  have h := pairElim 1 (by decide) (.conjLeft (returnNote ok (reversed ok l q)))
  have left := cellSlot ((dropCons (Δ := Δ) .zero (Env.get m j) (push (Env.get m i) .zero)).eqTrans
    (dropZero _))
  have right := lookupFirst (Δ := Δ) (Env.get m j) (push (Env.get m i) .zero)
  exact .conjIntro (Occurrence.transport (.refl _) (Inputs.value (shiftHit B left)) (.conjLeft h))
    (Occurrence.transport (.refl _) (Inputs.value (shiftHit B right)) (.conjRight h))
end Mixed
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
