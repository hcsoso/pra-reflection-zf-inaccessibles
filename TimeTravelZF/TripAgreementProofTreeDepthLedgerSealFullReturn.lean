import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastHandler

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

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {tape arg out : Term n}

def resolveReturn (arr : LeftPlan.Returned Δ driver gate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (ready : Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  let l := Annotation.left t
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (branchAssumption _)) ?_ ?_
  · exact special ⟨liftLanding _ arr.back,assumeEq,
      .impElim (PRA.under _ (.conjLeft arr.back.site)) assumeEq,
      PRA.under _ arr.safe,PRA.under _ arr.past⟩ (PRA.under _ clr) (PRA.under _ ready)
  · have state := Proof.conjLeft (Proof.conjLeft ready)
    have extra := Proof.conjRight (Proof.conjLeft ready)
    have nz : Proof (nonzeroTerm l :: Δ) (nonzeroTerm l) := branchAssumption _
    have ticket := PRA.under (nonzeroTerm l) arr.ticket
    have safe := PRA.under (nonzeroTerm l) arr.safe
    have site := PRA.under (nonzeroTerm l) arr.site
    have past := PRA.under (nonzeroTerm l) arr.past
    have back := liftLanding (nonzeroTerm l) arr.back
    exact step (labels := labels) (tape := tape)
      ⟨resumeTicket ticket nz back.run,Depth.fetch safe site nz,
        safe,past,back.data,back.bindings,
        restoredBound s (.conjLeft (.conjRight ticket)) (originFetch past site nz)⟩
      (Clear.fetch _ (PRA.under _ clr) site nz)
      (PRA.under _ (.conjIntro (.conjIntro (.conjRight (.conjRight state)) extra)
        (.conjRight (.conjRight ready))))

def moveGeometry (a d u v j z : Term n)
    (old : LeftPlan.Frozen Δ labels tape N p s log stack trees)
    (geo : Proof Δ (GeometryArchive.valid labels s log trees)) :
    Proof Δ (GeometryArchive.valid labels (result s a d u v j z) log trees) :=
  GeometryArchive.trip _ _ _ _ _ _ (.conjLeft old.pagesOk) (LeftPlan.Pages.board old.pagesOk)
    old.guard old.book geo

def completeReturn (old : LeftPlan.Frozen Δ labels tape N p s log stack trees)
    (geo : Proof Δ (GeometryArchive.valid labels s log trees))
    (site : Proof Δ (pointsTo log (size log) (sourceF r) t r))
    (ticket : Proof Δ (Mixed.ticket N p s (sourceF r) (Mixed.payload t) t))
    (ready : Proof Δ (LeftPlan.completeAt labels tape N p s log stack trees t r arg out))
    (head : Proof Δ (Geometry.ok labels (Mixed.boardFor s t) out))
    (tapeOk : Proof Δ (TapeGeometry.valid labels tape (Mixed.boardFor s t))) :
    Proof Δ (completeAt labels tape N p s log stack trees t r arg out) := by
  have live := Proof.conjRight (Proof.conjRight (Proof.conjRight ticket))
  have past := (Denials.useLive live).past
  have sync := Stay.saved (Proof.conjLeft old.pagesOk) (LeftPlan.Pages.board old.pagesOk) (Color.slotMem past)
  have rows := Proof.conjLeft (Guard.fetch old.guard site)
  have facts := Ledger.Saved.fetch old.book site
  have rest := GeometryKeep.resume (Annotation.keyData t) (Annotation.markData t)
    (Annotation.pivot t) (origin t) (Annotation.markDot t) rows sync facts (GeometryArchive.fetch geo site)
  exact .conjIntro ready (.conjIntro live (.conjIntro tapeOk (.conjIntro (moveGeometry _ _ _ _ _ _ old geo)
    (Geometry.add rest head))))

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
