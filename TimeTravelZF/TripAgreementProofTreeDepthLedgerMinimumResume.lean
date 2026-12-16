import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumSingleton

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

variable {arg out : Term n}

def restored (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out) :
    Proof Δ (Context.checks ((source driver).budget p) p (Mixed.boardFor s t) log
      (Annotation.frame t) (push (sourceF r) (Links.context r))
      (shifted arg (origin t) (Annotation.deps t)) (push out (Env.get trees (Links.number r)))) := by
  have eq : Proof Δ (.eq (Mixed.frameFor t) (Annotation.frame t)) := Mixed.selectZero _ _ old.zero
  have data := mapOne bindings eq.symmEq
  exact Context.reframe (.conjIntro (mapOne .leftCode data) (mapOne .rightCode data))
    (Store.current old.back.data)

/-- A reply to the saved question at j must offer a smaller i. The
receiver at slot zero and the denial at i+1 are read after transport. -/
def respondAt (A : F)
    (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (joint : Proof Δ (resumed labels ((source driver).budget p) p s log stack trees t r arg out))
    (matchAt : Proof Δ (Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)))
    (step : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p (.unary .succ i) R)
    (trigger : ∀ {F : Formula n}, Trigger (F :: Δ) driver gate p (.unary .succ i) R) : Proof Δ R := by
  let hist := Mixed.traceFor g t
  let board := Mixed.boardFor s t
  let x := Cert.sent (origin t) arg
  have unpack := accept A matchAt (restored old) joint
  have answer := send A (pair hist board) (Annotation.frame t) (Proof.conjLeft unpack) (Proof.conjRight unpack)
  have receiver := Proof.conjLeft (Proof.conjRight answer)
  have proof := Proof.conjRight (Proof.conjRight answer)
  have rows := singleStore old.back.data receiver
  have checked := singleChecks joint receiver
  have denied := memHead (Δ := Δ) (neg (goal A)) .zero
  have call := invokeChecked rows checked denied proof
  have emit := emitReply ((source driver).budget p) p hist board x (Annotation.deps t)
    (Proof.conjLeft (Proof.conjRight matchAt))
  have run := returnTrip (recodeSpecial old) (Proof.conjLeft old.sites) rows emit
  exact Build.continueAt (.conjIntro old.sites old.past) rows denied call run step trigger

end Minimum.Reply

def dispatchSpecialMinimum {arg out : Term n}
    (state : Proof Δ (special driver (withMinimum gate) p i g s log stack trees t r arg out labels))
    (other : Proof Δ (.imp (.eq (.unary gate (Links.target t r)) .one) R))
    (step : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver (withMinimum gate) p (.unary .succ i) R)
    (trigger : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver (withMinimum gate) p (.unary .succ i) R) :
    Proof Δ R := by
  refine splitMinimum (decodeSpecial state) ?_ other
  intro A _
  let test := Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)
  have st := PRA.under test state
  exact .impIntro (Minimum.Reply.respondAt A (decodeSpecial st) (extractSpecial st)
    (branchAssumption _) step trigger)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
