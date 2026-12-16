import TimeTravelZF.SeparateBridge

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

open Source.Skeleton (hole)
def seed := selectMatrix 0 2 (.proj 0)

def fill (i m : Nat) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app (hole seed i m) xs) (Pure.image (Transfer.atMap (selectP i (m+1)) a))) := by
  have scope := Raise.scope (Transfer.selectBound (i := 0) (m := 2) (by decide)) .zero sc
  have t := Transfer.slotsEq (selectP i m) (Transfer.translatedSlots (selectP 0 2) sc e)
  exact t.eqTrans ((Pure.renameFormula (selectP i m) .zero scope).symmEq.eqTrans
    (mapOne (Source.translate templates) (Fusion.plugged i m sc)))

def filled (i m : Nat) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app (TriggerKeys.embedCode.apply₁ (hole seed i m)) xs)
      (rendered (Transfer.atMap (selectP i (m+1)) a))) :=
  (unaryComp TriggerKeys.embedCode _ xs (fill i m sc e)).eqTrans (renderOpen _).symmEq

def fixedOne : Slot Δ liftIndex 2 0 1 1 :=
  (Rename.underSucc liftIndex .zero .one .zero).eqTrans (mapOne .succ (holds 0))

def raiseTwo : Slot Δ liftIndex 2 0 2 3 :=
  (Rename.underSucc liftIndex .one .one .zero).eqTrans (mapOne .succ (raisesUnder 0))

def belowTwo (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs liftIndex 2 0 (arg 0 3).p (TriggerKeys.embedCode.apply₁ (hole seed 0 3)) :=
  Witness.change (Transfer.arg 0 3 sc e) (filled 0 3 sc e)
    (fuse (Fusion.protect 1 1) (Transfer.selectBound (i := 0) (m := 3) (by decide)) sc)

def law := (lawP 0 1 2).p
def shiftedLaw (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs liftIndex 0 0 (fixed 10 law) (liftRaw (.proj 0)) :=
  Witness.exP (Witness.negP (Witness.exP (Witness.negP
    (Witness.iffP (raw xs (holds 1) fixedOne)
      (Witness.bothP (raw xs (holds 1) raiseTwo) (belowTwo sc e))))))

def shiftExtracted (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (eq : Proof Δ (.eq (.app p xs) (.app law xs))) :
    On Δ xs liftIndex 0 0 (fixed 10 p) (liftRaw (.proj 0)) :=
  Witness.change ((fixedEq 10 eq).eqTrans (fixedEq 10 (Proof.refl _)).symmEq)
    (.refl _) (shiftedLaw sc e)

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
