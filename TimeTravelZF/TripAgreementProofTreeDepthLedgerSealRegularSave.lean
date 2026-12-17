import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularView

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

def Rows.save (g : Term n) (old : Rows Δ labels tape N p s log w ctx xs ann refs ms cs)
    (sync : Proof Δ (Stay.synced labels s)) (sizeEq : Proof Δ (.eq (size tape) (Support.clock s))) :
    Rows Δ (Support.Check.Origin.next labels (.numeral 2)) (Support.Check.Origin.next tape (.numeral 2))
      N p (view (Exit.dst N s g) (Exit.page N s g)) log w ctx xs ann refs ms cs := by
  have lt := Seal.later N s (Anchor.index s g) (.numeral 2) sizeEq
    (Support.Check.Origin.nextSize _ _ _ sizeEq)
  refine ⟨Track.Batch.saveRows g old.packets,Move.save g old.context,old.linked,
    Transport.save g old.context old.safety,old.arithmetic,
    Stay.cut g (blankRise _ _) old.context sync old.ledger,PhysicalRows.save g old.context old.physical,
    Keep.rows ?_ (blankRise labels (.numeral 2)) ?_ (blankRise tape (.numeral 2)) lt
      old.context sync old.ledger old.records,
    GeometryKeep.rows ?_ (blankRise labels (.numeral 2)) ?_ old.context sync old.ledger old.geometry⟩
  · rw [Cert.riseView,Cert.risePage]
    exact Stay.save _ _ _ _
  · rw [Cert.riseView,Cert.risePage]
    exact Track.Batch.savePage _ _ _ _
  · rw [Cert.riseView,Cert.risePage]
    exact Stay.save _ _ _ _
  · rw [Cert.riseView,Cert.risePage]
    exact Geometry.Moves.save _ _ _ _

def pinLabels (labels s : Term n) :=
  Support.Check.Origin.next (Snapshot.extend labels (remainingPads s)) .one

def pinBlock (y : Term n) (ok : Proof Δ (Anchor.valid N g s)) (pos : Proof Δ (nonzeroTerm (amount s)))
    (old : Proof Δ (Snapshot.holds N s labels tape p log stack trees w ctx xs ann refs ms cs)) :
    Proof Δ (Snapshot.holds N (pinned N g s y) (pinLabels labels s) (pinLabels tape s)
      p log stack trees w ctx xs ann refs ms cs) :=
  Snapshot.advance y .zero (Snapshot.carry ok pos old)

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
