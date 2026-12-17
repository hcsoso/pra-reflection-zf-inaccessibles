import TimeTravelZF.TripAgreementProofTreeRowsPoints
import TimeTravelZF.TripAgreementProofTreeDepthLedgerDynamicTransfer
import TimeTravelZF.TripAgreementProofTreePathRetainAuxInduction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

namespace Check
open Depth Depth.Ledger Annotation
variable {labels tape bound : Term n}

def facts (dir : Proof Δ (direction rev op k t v f y g))
    (old : Proof Δ (Facts.entry labels s y g x)) :
    Proof Δ (Facts.entry labels s v f x) := by
  have tag := Direction.tagAt dir
  have prior := Proof.conjRight old
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_)
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 0)
    have e := Direction.pairPoints (idx := 0) (PRA.under P dir) (by decide) assumeEq
    exact Facts.changeEq (.conjLeft e) (.conjRight e)
      (.impElim (PRA.under P (.conjLeft old)) ((PRA.under P tag).eqTrans assumeEq))
  · let P := Formula.eq (hd f) (.numeral 1)
    have e := Direction.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
    have top := Proof.impElim (PRA.under P (Proof.conjLeft prior)) ((PRA.under P tag).eqTrans assumeEq)
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ (.conjRight e)) (.conjLeft top))
      (Facts.changeMember (.conjLeft e) (.conjRight e) (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 3)
    have e := Direction.single (idx := 3) (PRA.under P dir) (by decide) (by decide) assumeEq
    have top := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight prior)))
      ((PRA.under P tag).eqTrans assumeEq)
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ e) (.conjLeft top))
      ((Proof.conjLeft (reflex s e)).symmEq.eqTrans (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 4)
    have e := Direction.single (idx := 4) (PRA.under P dir) (by decide) (by decide) assumeEq
    have top := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior))))
      ((PRA.under P tag).eqTrans assumeEq)
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ e) (.conjLeft top))
      (moveTag (reflex s e) (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 5)
    have e := Direction.rowPoint (PRA.under P dir) assumeEq
    exact Subject.change e (.refl _) (tailEqOf (tailEqOf (PRA.under P (Direction.numbers dir))))
      (.impElim (PRA.under P (.conjRight (.conjRight (.conjRight prior))))
        ((PRA.under P tag).eqTrans assumeEq))

def physicalEntry (dir : Proof Δ (direction rev op k t v f y g))
    (old : Proof Δ (Physical.atFrame s y g)) : Proof Δ (Physical.atFrame s v f) := by
  have tag := Direction.tagAt dir
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) (.numeral 0)
    have e := Direction.pairPoints (idx := 0) (PRA.under P dir) (by decide) assumeEq
    have h := Physical.reindex (Proof.conjLeft e) (Proof.conjRight e) (PRA.under P old)
    exact .impElim (.conjLeft h) ((PRA.under P tag).eqTrans assumeEq)
  · let P := Formula.eq (hd f) (.numeral 1)
    have e := Direction.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
    have h := Physical.reindex (Proof.conjLeft e) (Proof.conjRight e) (PRA.under P old)
    exact .impElim (.conjLeft (.conjRight h)) ((PRA.under P tag).eqTrans assumeEq)
  · let P := Formula.eq (hd f) (.numeral 2)
    have e := Direction.pairPoints (idx := 2) (PRA.under P dir) (by decide) assumeEq
    have h := Physical.reindex (Proof.conjLeft e) (Proof.conjRight e) (PRA.under P old)
    exact .impElim (.conjRight (.conjRight h)) ((PRA.under P tag).eqTrans assumeEq)

def ledger : Check := ⟨TreeCheck.step,.labels⟩
def physical : Check := ⟨Physical.step,.board⟩

def ledgerProof : Preserved ledger where
  read tree chk := .conjRight (TreeCheck.read tree chk)
  make dir tree chk kids :=
    TreeCheck.make _ _ (.conjIntro (facts dir (.conjLeft (TreeCheck.read tree chk))) kids)

def physicalProof : Preserved physical where
  read tree chk := .conjRight (Physical.read tree chk)
  make dir tree chk kids :=
    Physical.make _ _ (.conjIntro (physicalEntry dir (.conjLeft (Physical.read tree chk))) kids)

end Check

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
