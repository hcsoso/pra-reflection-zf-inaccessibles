import TimeTravelZF.TripAgreementProofTreeDepthLedgerPrefix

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

open Support (clock startPair)
open Support.Check.Origin (pad padKeep padSize timeRun timeDraw)

def bornAt (N s x : Term n) (lt : Proof Δ (Internal.lower l (.unary .succ k)))
    (h : Proof Δ (Travel.slot labels (plus (clock s) k) mark)) :
    Proof Δ (tagged labels (output N s x l) (plus (count s) k) mark) := by
  let st := startPair N s x l
  let before := Birth.ins N st k
  let key := Birth.baseAt N st k
  let dot := newborn N before key
  have len : Proof Δ (.eq (count before) (plus (count s) k)) :=
    (growIns.widthEq k (beginIns N s x l)).eqTrans
      (mapTwo .add (mapOne Lists.size (prepareDots _ _ _ _)) (.refl _))
  have tick : Proof Δ (.eq (clock before) (plus (clock s) k)) :=
    (timeRun growIns k (beginIns N s x l)).eqTrans
      (mapTwo .add (mapOne Lists.size (preparePages _ _ _ _)) (.refl _))
  have atBirth : Proof Δ (Travel.slot (dots (Birth.ins N st (.unary .succ k))) (plus (count s) k) dot) :=
    (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode (insNext N st k))) len.symmEq).eqTrans
      (newSlot N before key)
  have fresh : Proof Δ (Travel.slot (dots (mid N s x l)) (plus (count s) k) dot) :=
    (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode
      (mapThree Draw.insertRun lt.symmEq (.refl st) (.refl N)))) (.refl _)).eqTrans
        (morePoints _ _ _ _ atBirth)
  have actual := Inputs.value (growLoop.points l (loopZero N (mid N s x l)) fresh)
  have flagEq : Proof Δ (.eq (fst dot) .zero) :=
    (pairFields.left _ _).eqTrans (succBranch _ _ _)
  have stampEq : Proof Δ (.eq (Travel.stamp dot) (clock before)) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  exact .conjIntro ((mapOne .leftCode actual).eqTrans flagEq)
    ((mapTwo Lists.lookup (.refl _) ((mapOne .leftCode (mapOne .rightCode actual)).eqTrans
      (stampEq.eqTrans tick))).eqTrans h)


def bankLabels (labels : Term n) :=
  pad (snoc (Support.Check.Origin.next labels (.numeral 3)) bank) .one

def bankExtends (labels : Term n) : Extends labels (bankLabels labels) :=
  fun h => padKeep _ (Birth.keep _ (Support.Check.Origin.nextKeep _ h))

def bankSize (N g : Term n) (sync : Proof Δ (.eq (size labels) (clock s))) :
    Proof Δ (.eq (size (bankLabels labels)) (clock (Multi.bankBoard N s g))) := by
  have pre := Support.Check.Origin.nextSize N (index s g) (.numeral 3) sync
  have one := (Birth.length _ bank).eqTrans ((mapOne .succ pre).eqTrans
    ((mapOne .succ (addZero _).symmEq).eqTrans (addSucc _ .zero).symmEq))
  exact (padSize _ _).eqTrans ((mapTwo .add one (.refl _)).eqTrans (timeDraw _ _ _ _).symmEq)

def bankTop (N g : Term n) (sync : Proof Δ (.eq (size labels) (clock s))) :
    Proof Δ (tagged (bankLabels labels) (Multi.bankBoard N s g) (plus (count s) (.numeral 6)) bank) := by
  let pre := Multi.firstBank N s g
  have start := Support.Check.Origin.nextSize N (index s g) (.numeral 3) sync
  have hit := bornAt N pre (Multi.bankBase s) (withinSelf .one)
    (labels := bankLabels labels) (mark := bank)
    (padKeep _ ((mapTwo Lists.lookup (.refl _) ((addZero _).eqTrans start.symmEq)).eqTrans
      (Birth.last _ _)))
  have idx : Proof Δ (.eq (plus (count pre) .zero) (plus (count s) (.numeral 6))) :=
    (addZero _).eqTrans ((outputCount N s (index s g) (.numeral 3)).eqTrans
      ((addAssoc _ _ _).eqTrans (mapTwo .add (.refl _) (numeralSum 3 3))))
  have e := mapTwo getDefault (Proof.refl (dots (Multi.bankBoard N s g))) idx
  exact moveTag (.conjIntro (mapOne .leftCode e) (mapOne .leftCode (mapOne .rightCode e))) hit

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
