import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealTravel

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

namespace Seal
variable {tape bound e yes : Term n}

open Support (clock)
open Support.Check.Origin (pad padSize padKeep timeNext timeDraw)

def before (tape : Term n) := pad (pad tape (.numeral 2)) .one
def write (tape i j yes body : Term n) :=
  snoc (before tape) (record (size (before tape)) (payload i j yes) body)

def grows (tape i j yes body : Term n) : Extends tape (write tape i j yes body) :=
  fun h => Birth.keep _ (padKeep _ (padKeep _ h))

def writeSize (N g i j yes body : Term n) (sync : Proof Δ (.eq (size tape) (clock s))) :
    Proof Δ (.eq (size (write tape i j yes body)) (clock (post N s g .zero))) := by
  have eq := (padSize (Δ := Δ) (pad tape (.numeral 2)) .one).eqTrans
    (mapTwo .add ((padSize _ _).eqTrans (mapTwo .add sync (.refl _))) (.refl _))
  exact (Birth.length _ _).eqTrans ((mapOne .succ eq).eqTrans
    ((addSucc _ _).symmEq.eqTrans (timeDraw _ _ _ _).symmEq))

def markTick (N s g : Term n) :
    let d := Birth.mark N (prior N s g .zero)
    Proof Δ (.eq (clock (post N s g .zero)) (.unary .succ (Travel.stamp d))) :=
  (mapOne Lists.size (mapOne .leftCode (Birth.finish N (mid N s g (.numeral 2)) .zero))).eqTrans
    ((timeNext _ _ _).eqTrans (mapOne .succ (freshTime _ _).symmEq))

def written (N g i j yes body : Term n) (sync : Proof Δ (.eq (size tape) (clock s))) :
    let d := Birth.mark N (prior N s g .zero)
    Proof Δ (ticket (write tape i j yes body) (clock (post N s g .zero))
      (Travel.stamp d) (payload i j yes)) := by
  have eq := writeSize N g i j yes body sync
  have idx := Proof.impElim (Proof.succInj _ _)
    ((Birth.length _ _).symmEq.eqTrans (eq.eqTrans (markTick _ _ _)))
  exact reticket idx (.refl _) (issue (replaceBound eq (.refl _) (inside (Birth.last _ _)))
    (Birth.last _ _))

def drawImage (N g : Term n) (h : Proof Δ (boundedSame s i x)) :
    let d := Birth.mark N (prior N s g .zero)
    Proof Δ (atImage (post N s g .zero) d i x) := by
  have early := extendBound (fitOfGap (widthAt (Δ := Δ) N s g).symmEq) (Proof.conjLeft h)
  have first := Birth.oldSlot N .zero (Inputs.available early)
  exact witness ((mapTwo Lists.lookup (freshHist N (Birth.roof N (prior N s g .zero))) (.refl _)).eqTrans
    (rangeSlot (inside first))) (drawSame N g _ h)

def writeCheck (N g yes body : Term n) (sync : Proof Δ (.eq (size tape) (clock s)))
    (left : Proof Δ (boundedSame s i x)) (right : Proof Δ (boundedSame s j y)) :
    let u := plus (count s) (.numeral 2)
    Proof Δ (check (post N s g .zero) (write tape i j yes body) (clock (post N s g .zero)) x y
      (code u (.unary .succ u) i j yes)) := by
  have key := (widthAt (Δ := Δ) N s g).symmEq
  have head : Proof Δ (.eq i (fst (payload i j yes))) := (pairFields.left _ _).symmEq
  have tail : Proof Δ (.eq j (fst (snd (payload i j yes)))) :=
    (Annotation.head (pairFields.right i (pair j yes))).symmEq
  exact pack (mapTwo .nodeCode (.refl _) (mapTwo .pairCode key
    (mapTwo .pairCode (mapOne .succ key) (.refl _)))) (writeLoc (drawReserve _ _ _ _).live)
    (.conjIntro (moveImage (.refl _) head (drawImage _ _ left))
      (moveImage (.refl _) tail (drawImage _ _ right))) (written _ _ _ _ _ _ sync)

end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
