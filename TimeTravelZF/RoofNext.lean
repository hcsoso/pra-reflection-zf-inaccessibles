import TimeTravelZF.RoofControls

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

variable {k : Term n}

def outputBase (N x k : Term n) (h : Proof Δ (Internal.lower (count s) (.unary .succ y))) :
    Proof Δ (Internal.lower (count (output N s x k)) (.unary .succ y)) :=
  extendBound (fitOfGap (outputCount N s x k).symmEq)
    (extendBound (fitOfGap (.refl (plus (count s) k))) h)

def outputCeiling (N x : Term n) (pos : Proof Δ (nonzeroTerm k))
    (h : Proof Δ (Internal.lower (count s) (.unary .succ y))) :
    Proof Δ (nonzeroTerm (ceilingsAt (output N s x k) y)) := by
  have m := (growIns.widthEq (Δ := Δ) k (beginIns N s x k)).eqTrans
    (mapTwo .add (mapOne Lists.size (prepareDots N s x k)) (.refl _))
  have pre := growLoop.widthEq (Δ := Δ) (.unary .pred k) (loopZero N (mid N s x k))
  have priorBound := extendBound (fitOfGap pre.symmEq) (extendBound (fitOfGap m.symmEq) h)
  have e := (mapThree Draw.roofRun (Proof.impElim (zeroCases k) pos)
    (.refl (mid N s x k)) (.refl N)).eqTrans (loopNext _ _ _)
  have ds := mapOne .leftCode (mapOne .rightCode e)
  have down := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))
  exact liveEq (mapThree ceilings ds.symmEq down.symmEq (.refl _)) (roofCeiling N priorBound)

def predLower (p : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (Internal.lower (.unary .pred a) b) :=
  fitOfGap (((predSucc _).symmEq.eqTrans (mapOne .pred (succAdd _ _).symmEq)).eqTrans
    (mapOne .pred p))

def notLast (p : Proof Δ (Internal.lower a (.unary .succ .one))) :
    Proof Δ (Formula.eq a .one).neg := by
  have nz := positiveOf (predLower p)
  exact .impIntro (.impElim (PRA.under _ nz)
    ((mapOne .pred assumeEq).eqTrans (predSucc .zero)))

def nextReady (pos : Proof Δ (nonzeroTerm k))
    (h : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (room : Proof Δ (Internal.lower (amount (output N s x k)) (.unary .succ .one))) :
    DrawReady Δ (output N s x k) y :=
  ⟨outputBase N x k h,outputCeiling N x pos h,positiveOf (withinPrev room),
    .impIntro (.absurd (.impElim (PRA.under _ (notLast room)) assumeEq))⟩

def afterReset (x : Term n) (pos : Proof Δ (nonzeroTerm k))
    (h : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (one : Proof Δ (.eq (amount s) .one))
    (room : Proof Δ (Internal.lower N (.unary .succ .one))) :
    DrawReady Δ (output N s x k) y :=
  nextReady pos h (replaceBound ((mapOne .leftCode (reset N x k one)).eqTrans
    (pairFields.left _ _)).symmEq (.refl _) room)

def afterDecrement (N x : Term n) (pos : Proof Δ (nonzeroTerm k))
    (h : Proof Δ (Internal.lower (count s) (.unary .succ y)))
    (room : Proof Δ (Internal.lower (amount s) (.unary .succ (.unary .succ .one)))) :
    DrawReady Δ (output N s x k) y :=
  nextReady pos h (replaceBound ((mapOne .leftCode
    (decrement N x k (notLast (withinPrev room)))).eqTrans
      (pairFields.left _ _)).symmEq (.refl _) (predLower room))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
