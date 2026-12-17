import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackReturnCases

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


namespace Uniform

open Minimum.Reply (weakenReturn)
open SetLog (tag)

def setOutputs (old : SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (selected : Proof Δ (SetLog.applies (Links.target t r))) :
    Outputs Δ driver p (.unary .succ i) := by
  have h := Proof.conjLeft (Proof.conjLeft full)
  have D := SetLog.fetch (Proof.conjLeft (Proof.conjRight h)) (Proof.conjLeft h) old.zero selected
  have L := LeftPlan.continueGeometryOutputs (weakenReturn (tag t 3) old) assumeEq
    (PRA.under _ selected) (PRA.under _ clr) (PRA.under _ full)
  have side := (D.under (tag t 4)).right assumeEq
  have B := continueRightOutputs (weakenReturn (tag t 4) old) (PRA.under _ clr) (PRA.under _ full)
    assumeEq (SetLog.receiveThree (PRA.under _ old.back.data) (PRA.under _ h) side.reply.source) side
  have data := (D.under (tag t 5)).collection assumeEq
  have C := continueCollectionOutputs (weakenReturn (tag t 5) old) (PRA.under _ clr) (PRA.under _ full)
    assumeEq (SetLog.receiveThree (PRA.under _ old.back.data) (PRA.under _ h) data.1.source) data.1 data.2
  refine ⟨L.terms ++ (B.terms ++ C.terms),?_⟩
  intro R use
  exact D.classify
    (fun _ => L.run (fun m => use (List.mem_append_left _ m)))
    (fun _ => B.run (fun m => use (List.mem_append_right _ (List.mem_append_left _ m))))
    (fun _ _ => C.run (fun m => use (List.mem_append_right _ (List.mem_append_right _ m))))

set_option maxHeartbeats 2600000 in
/-- Assemble a finite family before testing the minimum, set and
regularity alternatives. The list does not depend on the case proofs
that the resulting continuation will receive. -/
def specialOutputs (old : SpecialReturn Δ driver replayGate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out)) :
    Outputs Δ driver p (.unary .succ i) := by
  let P := SetLog.applies (Links.target t r)
  let Q := Formula.eq (.unary Regular.Gate.code (Links.target t r)) .one
  let row := fun A => Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r)
  let family := fun A => Minimum.Reply.respondFullOutputs A (weakenReturn (row A) old)
    (PRA.under _ clr) (PRA.under _ full) (branchAssumption _)
  let S := setOutputs (weakenReturn P old) (PRA.under _ clr) (PRA.under _ full) assumeEq
  let B := Regular.dispatchRenewedOutputs (weakenReturn Q old) (PRA.under _ full) (PRA.under _ clr) assumeEq
  let L := Minimum.Gate.catalog.flatMap fun A => (family A).terms
  refine ⟨L ++ (S.terms ++ B.terms),?_⟩
  intro R use
  refine SetLog.splitReturn old (.conjLeft (.conjLeft full)) ?_ ?_ ?_
  · intro A mem
    exact .impIntro ((family A).run (fun m => use
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨A,mem,m⟩))))
  · exact fun _ => S.run (fun m => use (List.mem_append_right _ (List.mem_append_left _ m)))
  · exact .impIntro (B.run (fun m => use (List.mem_append_right _ (List.mem_append_right _ m))))

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
