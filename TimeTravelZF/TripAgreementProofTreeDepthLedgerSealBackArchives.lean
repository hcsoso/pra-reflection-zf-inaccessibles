import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackBoth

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

open Support.Check.Origin (Answer)
variable {more : Term n}

structure Archives (Δ : List (Formula n)) (labels tape N p s log stack trees : Term n) where
  frozen : LeftPlan.Frozen Δ labels tape N p s log stack trees
  saved : Proof Δ (GeometryArchive.valid labels s log trees)
  tapeOk : Proof Δ (TapeGeometry.valid labels tape s)

def archives (full : Proof Δ (Full.completeAt labels tape N p s log stack trees t r arg out)) :
    Archives Δ labels tape N p (Mixed.boardFor s t) log stack trees := by
  have left := Proof.conjLeft full
  have pages := Proof.conjRight (Proof.conjRight left)
  have rest := Proof.conjRight (Proof.conjRight full)
  exact ⟨LeftPlan.freeze pages (.conjLeft left) (.conjLeft (.conjRight left)),
    Geometry.State.saved (.conjRight rest),.conjLeft rest⟩

namespace Archives
variable (old : Archives Δ labels tape N p s log stack trees)
include old

def ledger : Proof Δ (Ledger.state labels s log trees .zero .zero .zero) :=
  .conjIntro (.conjLeft old.frozen.pagesOk) (.conjIntro (LeftPlan.Pages.board old.frozen.pagesOk)
    (.conjIntro old.frozen.book (TreeCheck.empty _ _)))

def trip (hit : Proof Δ (Travel.slot (fst s) k u))
    (dst : Proof Δ (Color.Checked.state (result s a d u v j z))) :
    Archives Δ labels tape N p (result s a d u v j z) log stack trees := by
  have pages := old.frozen.pagesOk
  have archive := LeftPlan.Pages.trip pages hit dst
  exact ⟨old.frozen.trip archive,Full.moveGeometry _ _ _ _ _ _ old.frozen old.saved,
    TapeGeometry.evolve (fun h => h) (.conjLeft pages) (LeftPlan.Pages.board pages)
      (LeftPlan.Pages.records pages) old.tapeOk⟩

def draw (x k : Term n) (E : Extends labels next) (E' : Extends (rise labels) (rise next))
    (T : Extends (rise tape) (rise more))
    (pages : Proof Δ (LeftPlan.pages next more N p (output N s x k) log))
    (geo : Proof Δ (TapeGeometry.valid next more (output N s x k))) :
    Archives Δ next more N p (output N s x k) log stack trees := by
  have A := Proof.conjLeft old.frozen.pagesOk
  have B := LeftPlan.Pages.board old.frozen.pagesOk
  have lt := later N s x k (Proof.conjLeft (Proof.conjRight old.frozen.pagesOk))
    (Proof.conjLeft (Proof.conjRight pages))
  have h := old.frozen
  exact ⟨⟨pages,Guard.draw x k h.guard,h.deep,Ledger.Saved.draw x k E' A B h.guard h.book,
    PhysicalSaved.evolve _ h.guard h.physical,SetLog.draw x k E h.sets,
    ArchiveCheck.draw x k E' T lt A B h.guard h.book h.seals⟩,
    GeometryArchive.draw x k E' A B h.guard h.book old.saved,geo⟩

end Archives

def restoredArchives (data : Answer Δ N s f t r h c b)
    (full : Proof Δ (Full.completeAt labels tape N p s log stack trees t r arg out)) :
    Archives Δ labels tape N p (restored N s t) log stack trees := by
  have before := archives full
  have dst := legal data.page.dots (extendBound data.paid (Denials.positive _))
    (LeftPlan.Pages.board before.frozen.pagesOk)
  exact before.trip data.page.dots.archived (.conjRight dst)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
