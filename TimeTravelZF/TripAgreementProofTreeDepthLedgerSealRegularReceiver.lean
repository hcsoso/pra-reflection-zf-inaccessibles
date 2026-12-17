import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealRegularChallenge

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

open Annotation (origin counter)
open Track.Batch (noteAt refAt images)
variable {arg out tape : Term n}

def receiver (stack r : Term n) := Env.get (Env.get stack (Links.number r)) .zero
def goal : Term n := val (form (Aux.minimal 0))

def resolve (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    let z := receiver stack r
    let b := Mixed.boardFor s t
    let w := Mixed.frameFor t
    Proof Δ (Track.caller ((source driver).budget p) p b log (sourceF (refAt z)) (hd (Annotation.deps t))
      (noteAt z) (refAt z) (Annotation.frame (noteAt z)) (Track.Batch.images z) goal w (Env.obj w)) := by
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (checkedRow row)))
  have slot : Proof Δ (Travel.slot (Links.context r) .zero (neg goal)) :=
    (mapTwo Lists.lookup eq (.refl .zero)).eqTrans (lookupFirst _ _)
  have stored := Proof.conjLeft (Proof.conjRight (Proof.conjLeft old.back.data))
  have rows := Minimum.Reply.restRows stored
  have entry := Inputs.atRow rows (inside slot)
  exact Track.Batch.decode (Inputs.change (Inputs.value slot) (Row.headSlot _) (.refl _) entry)
    (.refl _) (.refl _)

def destination (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (row : Proof Δ (.eq (.unary Gate.code (Links.target t r)) .one)) :
    let z := noteAt (receiver stack r)
    Proof Δ (routes (tableAt p) (Annotation.left z) (counter z) (Annotation.frame z)) := by
  have call := resolve old row
  have site := Mixed.fetch (Proof.conjLeft old.sites) (Proof.conjLeft (Track.useCaller call))
  have rule := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Track.currentTicket call)))
  exact .conjIntro (.impIntro (.conjLeft (.impElim (PRA.under _ (.conjLeft site)) assumeEq)))
    (.impIntro (.conjLeft (.conjRight (.impElim (PRA.under _ rule) (branchAssumption _)))))

end Seal.Regular
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
