import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularCharge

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

namespace Seal.Regular
open TriggerDraw

open Minimum.Build (destinations)
open SetLog (withSets)
variable {m : Term n}

def sites (a y d m ann refs : Term n)
    (old : Proof Δ (destinations (withSets Gate.code) log))
    (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (cap : Proof Δ (Internal.lower N (.numeral 2))) :
    Proof Δ (destinations (withSets Gate.code) (register N g s a y d m log question depsCtx ann refs)) := by
  let q := base N g s y
  have decision := Gate.admit a y d m log ann refs ok pos cap
  have fallback := SetLog.fallback (Proof.conjRight decision)
  have check := Minimum.Gate.fallbackPass Minimum.Gate.catalog fallback
  have charge := replaceBound (Birth.freshCredit N q).symmEq (Proof.refl _) (paid cap)
  have gate := (fundingTest _ (size log) question (count q) (Birth.fresh N q)
    .zero .zero (frame a y) (sheet N g s y) depsCtx (stash d m) ann refs).intro charge check
  exact .conjIntro (Depth.special (.conjLeft old) (.conjIntro (.conjLeft decision) gate))
    (originsSpecial _ _ _ _ _ _ _ _ _ _ (.conjRight old))

def excludeSet (k f j v pc l a y u ctx xs ann refs : Term n) :
    Proof Δ (SetLog.applies (Mixed.item k f j v pc l (frame a y) u ctx xs ann refs)).neg := by
  let P := SetLog.applies (Mixed.item k f j v pc l (frame a y) u ctx xs ann refs)
  have h := SetLog.shape (branchAssumption (Δ := Δ) P)
  have selector := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight h)))
  have tag : Proof (P :: Δ) (.eq (Support.Check.which (frame a y)) .zero) :=
    (mapOne .leftCode ((mapOne .pred (pairFields.left _ _)).eqTrans (predSucc .zero))).eqTrans leftZero
  have no : ∀ b : Nat, 0 ≠ b →
      Proof (P :: Δ) (Formula.eq (Support.Check.which (frame a y)) (.numeral b)).neg := by
    intro b hb
    exact .impIntro (.impElim (Anchor.distinct 0 b hb) ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  exact .impIntro (.impElim (no 5 (by decide)) (.impElim (.impElim selector
    (no 3 (by decide))) (no 4 (by decide))))

def preserveLog (N g s a y d m ann refs : Term n) (old : Proof Δ (SetLog.valid N t labels log)) :
    Proof Δ (SetLog.valid N t labels (register N g s a y d m log question depsCtx ann refs)) :=
  SetLog.skip old (excludeSet _ _ _ _ _ _ _ _ _ _ _ _ _)

def preserveClear (N g s a y d m ann refs : Term n) (old : Proof Δ (Clear.archive log)) :
    Proof Δ (Clear.archive (register N g s a y d m log question depsCtx ann refs)) :=
  Clear.special _ _ _ _ _ _ _ _ _ _ old

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
