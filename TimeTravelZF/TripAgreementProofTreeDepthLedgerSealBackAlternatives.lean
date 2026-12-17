import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackActions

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
variable {arg out tape bound e : Term n}
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def dispatchOutputs (clr : Proof Δ (Clear.archive log)) (old : Arrival Δ driver replayGate p i g s log stack trees ctx ann refs cs f a c)
    (ok : let t := pick ctx ann (neg f)
          let r := pick ctx refs (neg f)
          let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
          Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r a out)) :
    Outputs Δ driver p i := by
  let l := Annotation.left (pick ctx ann (neg f))
  have check := Proof.conjRight (Proof.conjRight (Proof.conjLeft (Proof.conjLeft ok)))
  have pointer := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft ok))
  refine Candidates.branch (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (branchAssumption _)) ?_
    (emitRun (labels := labels) (tape := tape) old.ordinary
      (Clear.fetch _ (PRA.under _ clr) (PRA.under _ pointer) (branchAssumption _))
      (PRA.under _ (.conjIntro (.conjIntro check (.conjRight (.conjLeft ok))) (.conjRight (.conjRight ok)))))
  exact emitReturn ⟨liftLanding _ old.back,assumeEq,
    .impElim (PRA.under _ (.conjLeft old.back.site)) assumeEq,
    PRA.under _ old.sites,PRA.under _ old.past⟩ (PRA.under _ clr) (PRA.under _ ok)

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {tape arg out : Term n}
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def resolveReturnOutputs (arr : LeftPlan.Returned Δ driver replayGate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (ready : Proof Δ (completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    Outputs Δ driver p i := by
  let l := Annotation.left t
  refine Candidates.branch (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (branchAssumption _)) ?_ ?_
  · exact emitReturn ⟨liftLanding _ arr.back,assumeEq,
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
    exact emitRun (labels := labels) (tape := tape)
      ⟨resumeTicket ticket nz back.run,Depth.fetch safe site nz,
        safe,past,back.data,back.bindings,
        restoredBound s (.conjLeft (.conjRight ticket)) (originFetch past site nz)⟩
      (Clear.fetch _ (PRA.under _ clr) site nz)
      (PRA.under _ (.conjIntro (.conjIntro (.conjRight (.conjRight state)) extra)
        (.conjRight (.conjRight ready))))

end Seal.Full

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open TriggerDraw
open SetLog (withSets)
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def respondOutputs (clr : Proof Δ (Clear.archive log))
    (safe : Proof Δ (Minimum.Build.destinations replayGate log))
    (rows : Proof Δ (Store.state ((source driver).budget p) p s log stack trees w ctx xs ann refs ms cs))
    (ok : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (eq : Proof Δ (.eq f h))
    (data : Proof Δ (TriggerDraw.verified labels ((source driver).budget p) p s log w h arg c))
    (record : Proof Δ (Tree.ok labels tape (size tape) s c))
    (geo : Proof Δ (Geometry.ok labels s c))
    (run : let t := pick ctx ann (neg f)
           Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t) (Mixed.nextFor t arg)) :
    Outputs Δ driver p i := by
  have sites := Proof.conjLeft safe
  have past := Proof.conjRight safe
  have path := Store.route (Proof.conjLeft sites) rows denied
  have prior := Proof.conjLeft data
  have use := Context.useExact (ProofTree.relabel (.refl _) eq.symmEq (.refl _) (Proof.conjLeft prior))
  have checks := Proof.conjRight prior
  have tail := Proof.conjRight checks
  have back := Store.land rows denied path run (Store.invoke rows denied use)
  have arrival : Arrival Δ driver replayGate p i g s log stack trees ctx ann refs cs f arg c :=
    ⟨back,sites,past,resumeAfter (PRA.under _ sites) (PRA.under _ past)
      (PRA.under _ rows) (PRA.under _ denied) (liftLanding _ back) (branchAssumption _)⟩
  exact dispatchOutputs clr arrival (applyAt ok rows denied use (.conjLeft checks) (.conjLeft tail)
    (.conjRight tail) (.conjRight data) record geo)

end Seal.Full

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}
open Annotation (origin)
variable {images : Term n}
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def resumeWithOutputs
    (old : Archives Δ labels tape ((source driver).budget p) p s log stack trees)
    (saved : Proof Δ (LeftPlan.saved ((source driver).budget p) p s log stack trees))
    (safe : Proof Δ (Depth.sites replayGate log)) (past : Proof Δ (origins log))
    (clr : Proof Δ (Clear.archive log))
    (call : Proof Δ (Track.caller ((source driver).budget p) p s log (sourceF r) x t r
      (Annotation.frame t) images h y (Env.obj y)))
    (data : Proof Δ (evidenceAt labels tape ((source driver).budget p) p s log y h arg c))
    (run : Synced Δ driver p (.unary .succ i) (Mixed.traceFor g t) (Mixed.boardFor s t)
      (Exit.next (tableAt p) (Mixed.frameFor t) (Annotation.deps t) arg (origin t))) :
    Outputs Δ driver p i := by
  have archive := old.frozen.pagesOk
  have board := LeftPlan.Pages.board archive
  have ev := returnEvidence call board data
  have draw := Proof.conjRight ev
  have head := Body.store (.conjIntro (.conjLeft ev) (.conjLeft draw)) (.conjLeft (.conjRight draw))
  have acc := (Track.read (Proof.conjLeft call)).acc
  have ticket : Proof Δ (Mixed.ticket ((source driver).budget p) p s (sourceF r) (Mixed.payload t) t) :=
    .conjIntro (.refl _) (.conjRight acc.value)
  have resumed := LeftPlan.rejoin old.frozen acc.index ticket (LeftPlan.Pages.resume archive ticket) head
  have ready := Full.completeReturn old.frozen old.saved acc.index ticket resumed
    (Proof.conjRight (Proof.conjRight draw))
    (TapeGeometry.evolve (fun h => h) (.conjLeft archive) board (LeftPlan.Pages.records archive) old.tapeOk)
  exact Full.resolveReturnOutputs ⟨LeftPlan.landing safe saved call run head,safe,past,acc.index,ticket⟩
    clr ready

end Seal.Back

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
