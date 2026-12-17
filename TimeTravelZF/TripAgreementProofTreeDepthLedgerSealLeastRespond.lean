import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastSingle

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

def respondFull (A : F)
    (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (matchAt : Proof Δ (Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p (.unary .succ i) R)
    (trigger : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p (.unary .succ i) R) : Proof Δ R := by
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
  exact Full.respond clr (.conjIntro old.sites old.past) rows checked denied (.refl _)
    (.conjIntro proof (.conjLeft drawn)) (.conjLeft (.conjRight drawn)) (.conjRight (.conjRight drawn))
    run step trigger

def weakenReturn (P : Formula n) (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out) :
    SpecialReturn (P :: Δ) driver gate p i g s log stack trees t r arg out :=
  ⟨liftLanding _ old.back,PRA.under _ old.zero,PRA.under _ old.guard,
    PRA.under _ old.sites,PRA.under _ old.past⟩

def minimumReturn
    (old : SpecialReturn Δ driver (withMinimum gate) p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (other : Proof Δ (.imp (.eq (.unary gate (Links.target t r)) .one) R))
    (step : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver (withMinimum gate) p (.unary .succ i) R)
    (trigger : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver (withMinimum gate) p (.unary .succ i) R) :
    Proof Δ R := by
  refine splitMinimum old ?_ other
  intro A _
  exact .impIntro (respondFull A (weakenReturn _ old) (PRA.under _ clr)
    (PRA.under _ full) (branchAssumption _) step trigger)

end Minimum.Reply
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
