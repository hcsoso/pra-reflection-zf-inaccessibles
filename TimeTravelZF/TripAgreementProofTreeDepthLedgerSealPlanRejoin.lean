import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanFrozen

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}

def completeAt (labels tape N p s log stack trees t r arg out : Term n) :=
  Formula.conj (SetLog.atReturn labels N p s log stack trees t r arg out)
    (.conj (atHead labels tape s log trees t r arg out)
      (pages labels tape N p (Mixed.boardFor s t) log))

def rejoin (old : Frozen Δ labels tape N p s log stack trees)
    (site : Proof Δ (pointsTo log (size log) (sourceF r) t r))
    (ticket : Proof Δ (Mixed.ticket N p s (sourceF r) (Mixed.payload t) t))
    (archive : Proof Δ (pages labels tape N p (Mixed.boardFor s t) log))
    (head : Proof Δ (Body.holds labels tape (size tape) N p (Mixed.boardFor s t) log
      (Annotation.frame t) (sourceF r) (sent (origin t) arg) out)) :
    Proof Δ (completeAt labels tape N p s log stack trees t r arg out) := by
  have after := old.trip archive
  have past := (Denials.useLive (Proof.conjRight (Proof.conjRight (Proof.conjRight ticket)))).past
  have sync := Stay.saved (Proof.conjLeft old.pagesOk) (Pages.board old.pagesOk) (Color.slotMem past)
  have rows := Guard.fetch old.guard site
  have data := Proof.conjLeft rows
  have facts := Ledger.Saved.fetch old.book site
  have opened := Proof.conjRight (Body.read head)
  have entry := Proof.conjLeft opened
  have checks := Proof.conjRight (Proof.conjLeft entry)
  have rest := Proof.conjRight checks
  refine .conjIntro (.conjIntro site (.conjIntro old.sets
    (.conjIntro (.conjIntro ?_ (.conjIntro ?_ ?_)) (.conjIntro ?_ after.sets))))
    (.conjIntro ?_ archive)
  · exact .conjIntro after.guard (Inspect.add
      (Depth.Transport.restore _ _ _ _ _ data (.conjRight rows)) (.conjLeft checks))
  · exact .conjIntro after.deep (Deep.add (Deep.Saved.fetch old.deep site) (.conjLeft rest))
  · exact .conjIntro (.conjLeft archive) (.conjIntro (Pages.board archive)
      (.conjIntro after.book (TreeCheck.add (Stay.resume _ _ _ _ _ data sync facts) (.conjRight rest))))
  · exact .conjIntro (Floyd.tripPhysical _ _ _ _ _ _ _) (.conjIntro after.physical
      (Physical.add (PhysicalRows.restore _ _ _ _ _ data (PhysicalSaved.fetch old.physical site))
        (.conjRight entry)))
  · exact .conjIntro (.conjLeft (.conjRight archive)) (.conjIntro after.seals
      (Tree.add (Keep.resume _ _ _ _ _ data sync facts (ArchiveCheck.fetch old.seals site))
        (.conjRight opened)))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
