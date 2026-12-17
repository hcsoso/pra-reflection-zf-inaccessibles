import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackAlternatives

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

namespace Minimum.Reply
open Seal Build
variable {tape arg out : Term n}
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def respondFullOutputs (A : F)
    (old : SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (matchAt : Proof Δ (Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r))) :
    Outputs Δ driver p (.unary .succ i) := by
  let hist := Mixed.traceFor g t
  let board := Mixed.boardFor s t
  let x := Cert.sent (origin t) arg
  let w := base (Annotation.frame t)
  let cs := Env.get trees (Links.number r)
  have active := Proof.conjRight (Regular.Snapshot.restored old full)
  have joint := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft active))
  have unpack := accept A matchAt (restored old) joint
  have answer := send A (pair hist board) (Annotation.frame t) (Proof.conjLeft unpack) (Proof.conjRight unpack)
  have receiver := Proof.conjLeft (Proof.conjRight answer)
  have proof := Proof.conjRight (Proof.conjRight answer)
  have rows := singleStore old.back.data receiver
  have checked := singleActive A (hd (Annotation.deps t)) w (Env.get cs .zero) active receiver
  have denied := memHead (Δ := Δ) (neg (goal A)) .zero
  have incoming := receiveDrawing A matchAt (restored old) active
  have body := descendDrawing A (Proof.conjLeft unpack) incoming
  have drawn := offerDrawing A w (lhs x) (rhs (rhs x))
    (Env.get (Annotation.deps t) (.unary .succ (lhs x))) cs body
  have emit := emitReply ((source driver).budget p) p hist board x (Annotation.deps t)
    (Proof.conjLeft (Proof.conjRight matchAt))
  have run := returnTrip (recodeSpecial old) (Proof.conjLeft old.sites) rows emit
  exact Full.respondOutputs clr (.conjIntro old.sites old.past) rows checked denied (.refl _)
    (.conjIntro proof (.conjLeft drawn)) (.conjLeft (.conjRight drawn)) (.conjRight (.conjRight drawn))
    run

end Minimum.Reply

namespace Seal.Regular
open TriggerDraw
open Track.Batch (noteAt refAt)
variable {tape m ann₀ refs₀ ms₀ cs₀ : Term n}
open SetLog (withSets)
variable {arg out : Term n}
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def dispatchRenewedOutputs (old : SpecialReturn Δ driver (withSets Gate.code) p i g s log stack trees t r arg out)
    (active : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (clear : Proof Δ (Clear.archive log))
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    Outputs Δ driver p (.unary .succ i) := by
  have reg := nextRegistration old active clear row
  have info := renewedWitness old active row reg
  have final := Proof.conjRight (Proof.conjRight reg)
  have data := Store.reframe (frameBack old.zero) (Proof.conjLeft final)
  exact Full.respondOutputs (.conjLeft (.conjRight reg)) (.conjLeft reg) data (.conjRight final)
    (deniedAt row) (targetEq 0) info.proof info.record info.geometry
    (selectedReturn old active row)

end Seal.Regular

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}
open Annotation (origin)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (Side rightHole)
variable {images : Term n}
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def continueRightOutputs (old : SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (tag : Proof Δ (SetLog.tag t 4))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 4))
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t)))) :
    Outputs Δ driver p (.unary .succ i) := by
  let x := Cert.sent (origin t) arg
  have issued := writeRight old tag data full
  have call := localCaller (denial (g := g) data.reply (Proof.conjRight parts))
  have env := LeftPlan.bindingsAt x data.reply.frame old.zero (Proof.conjLeft parts)
  exact resumeWithOutputs issued.archives
    (drawSaved _ _ (LeftPlan.moveSaved _ _ _ _ _ _ (LeftPlan.savedAt old.back.data)))
    old.sites old.past clr call
    (shiftedMember (.conjLeft env) (rightMember old tag data full))
    (runRight old tag data full parts)

end Seal.Back

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}
open Support.Check.Scope (argsOf bodyOf)
open Support.Check.Origin (Answer colHole)
open Support.Check (chosen)
open Annotation (origin)
open SetLog (withSets)
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def continueCollectionOutputs (old : SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (tag : Proof Δ (SetLog.tag t 5))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 5))
    (data : Answer Δ ((source driver).budget p) s (sourceF r) t r
      (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (slot : Proof Δ (Travel.slot (argsOf (Annotation.frame t)) (fst (bodyOf (Annotation.frame t)))
      (chosen (Annotation.frame t)))) :
    Outputs Δ driver p (.unary .succ i) := by
  let N := (source driver).budget p
  let w := Annotation.frame t
  let x := Cert.sent (origin t) arg
  let q := rep w
  let v := restored N s t
  let dest := recipient v q (lhs x) (argsOf w)
  have form := Proof.conjRight (Proof.conjRight (Proof.conjRight data.frame))
  have scope := Proof.impElim (Proof.conjRight (Proof.conjRight (Proof.conjRight form))) tag
  have early := Proof.conjLeft scope
  have edge := inputEdge old.back.data data full old.zero parts slot
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight (Proof.conjLeft full)))
  have graph := Proof.impElim data.page.graph (.refl _)
  have rows := compareRows (historyAfter g t) data.page.dots board graph early edge
  have joint := compareTarget (Proof.conjRight (Proof.conjRight scope)) rows
  have env := LeftPlan.bindingsAt x data.frame old.zero (Proof.conjLeft parts)
  have eq := mapTwo shiftSlots (mapTwo shiftSlots (Proof.conjLeft env) (Proof.refl (shift q)))
    (Proof.refl (offset v))
  have packed := Env.unpack (Proof.refl (Δ := Δ) dest)
  have cmp := ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight (Proof.conjLeft packed)
    (ObjectWalk.Reverse.flipValid (ObjectWalk.Reverse.resetRight eq joint)))
  have nums := (Proof.conjRight env).eqTrans (Proof.conjRight packed).symmEq
  have call := recipientCaller (finalCaller (g := g) data parts) cmp nums
  exact resumeWithOutputs (afterCross g data full) (afterSaved g (LeftPlan.savedAt old.back.data))
    old.sites old.past clr call (existential old tag data full parts)
    (runCollection old tag data full parts)

end Seal.Back

namespace Seal.LeftPlan
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
open Cert (sent)
variable {arg out tape : Term n}
open Seal.Back (replayGate)
open Seal.Back.Uniform (Candidates Outputs emitRun emitReturn)

def continueGeometryOutputs (back : SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 3))
    (selected : Proof Δ (SetLog.applies (Links.target t r)))
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    Outputs Δ driver p (.unary .succ i) := by
  have h := Proof.conjLeft (Proof.conjLeft full)
  have ok := Proof.conjLeft (Proof.conjRight (Proof.conjLeft full))
  have archive := Proof.conjRight (Proof.conjRight (Proof.conjLeft full))
  have row := SetLog.fetch (Proof.conjLeft (Proof.conjRight h)) (Proof.conjLeft h) back.zero selected
  have D := row.left tag
  have guard := recover D back.zero back.back.data h ok
  have parts := SetLog.receive back.back.data h D.reply.source
  have records := Pages.records archive
  have past := Proof.conjLeft (Proof.conjRight (Records.lookup records guard))
  have legal := Match.legal D records (Pages.boundTo archive) (Pages.board archive) guard
  have old := freeze archive h ok
  have mid := old.trip (Pages.trip archive past (Proof.conjRight legal))
  have geo := Proof.conjLeft (Proof.conjRight (Proof.conjRight full))
  have saved := Geometry.State.saved (Proof.conjRight (Proof.conjRight (Proof.conjRight full)))
  have arrived := landLeft back tag selected archive h ok
  have head := receiveGeometry D back.zero tag archive guard geo parts
  exact Full.resolveReturnOutputs arrived.1 clr (Full.completeReturn mid
    (Full.moveGeometry _ _ _ _ _ _ old saved) arrived.1.site arrived.1.ticket arrived.2 head
    (TapeGeometry.evolve (fun h => h) (.conjLeft archive) (Pages.board archive) records geo))

end Seal.LeftPlan

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
