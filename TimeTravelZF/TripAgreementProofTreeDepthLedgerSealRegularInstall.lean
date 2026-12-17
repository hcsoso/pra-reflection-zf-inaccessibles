import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularArchive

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

open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}

open Minimum.Build (destinations)
open SetLog (withSets)

def insertedLog (N g s a y d m log b c : Term n) :=
  register N g s a y d m log question depsCtx (annotations b c) (references b c)

def install (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (cap : Proof Δ (Internal.lower N (.numeral 2)))
    (safe : Proof Δ (destinations (withSets Gate.code) log))
    (clr : Proof Δ (Clear.archive log))
    (old : Proof Δ (Snapshot.holds N (offered N g s y) labels tape p log stack trees w ctx xs ann refs ms cs))
    (deny : Entry Δ labels tape N p (view (offered N g s y) (sheet N g s y)) log (frame a y) (neg goal) d b)
    (member : Entry Δ labels tape N p (view (offered N g s y) (sheet N g s y)) log (frame a y) memberFormula m c) :
    let l := insertedLog N g s a y d m log b c
    Proof Δ (.conj (destinations (withSets Gate.code) l)
      (.conj (Clear.archive l)
        (Snapshot.holds N (offered N g s y) labels tape p l (snoc stack (packets b c))
          (snoc trees (stash b c)) w ctx xs ann refs ms cs))) := by
  have rows := dependencies deny member
  exact .conjIntro (sites a y d m _ _ safe ok pos cap)
    (.conjIntro (preserveClear _ _ _ _ _ _ _ _ _ clr)
      (.conjIntro (Write.store rows (.conjLeft old)) (Write.full rows (.conjRight old))))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
