import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackMatrix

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

def preserved (g a d v j z : Term n)
    (prior : Proof Δ (LeftPlan.pages labels tape N p s log))
    (data : Proof Δ (evidenceAt labels tape N p s log w f x c)) :
    let next := Exit.dst N s g
    let page := Exit.page N s g
    Proof Δ (evidenceAt (blank labels) (blank tape) N p (result next a d page v j z) log w f x c) := by
  let next := Exit.dst N s g
  let page := Exit.page N s g
  have pages := LeftPlan.Pages.plain prior (Anchor.index s g) (.numeral 2)
  have sync := Stay.current (Proof.conjLeft prior) (LeftPlan.Pages.board prior)
  have len := later N s (Anchor.index s g) (.numeral 2) (Proof.conjLeft (Proof.conjRight prior))
    (Proof.conjLeft (Proof.conjRight pages))
  have draw := Proof.conjRight data
  have body := Body.store (.conjIntro (Proof.conjLeft data) (Proof.conjLeft draw))
    (Proof.conjLeft (Proof.conjRight draw))
  have cut := Body.save g (blankRise _ (.numeral 2)) (blankRise _ (.numeral 2)) len sync body
  have geo : Proof Δ (Geometry.ok (blank labels) (view next page) c) := by
    refine TapeGeometry.carry ?_ (blankRise _ _) ?_ sync body (.conjRight (.conjRight draw))
    · unfold page next
      rw [Cert.riseView,Cert.risePage]
      exact Stay.save _ _ _ _
    · unfold page next
      rw [Cert.riseView,Cert.risePage]
      exact Geometry.Moves.save _ _ _ _
  have hit := (drawReserve (Δ := Δ) N s (Anchor.index s g) .zero).page
  have here := Stay.saved (Proof.conjLeft pages) (LeftPlan.Pages.board pages) (Color.slotMem hit)
  have thawed := Body.read (Body.restore a d v j z here cut)
  have geometry : Proof Δ (Geometry.ok (blank labels) (result next a d page v j z) c) := by
    refine TapeGeometry.carry ?_ (fun h => h) ?_ here cut geo
    · rw [Cert.riseView,Cert.riseResult]
      exact Stay.restore _ _ _ _ _ _ _
    · rw [Cert.riseView,Cert.riseResult]
      exact Geometry.Moves.thaw _ _ _ _ _ _ _
  have arg := Proof.conjLeft (Proof.conjRight thawed)
  have checked := Proof.conjLeft arg
  have eq := Context.ownerEq (Proof.conjLeft (Proof.conjLeft data))
  exact .conjIntro (.conjIntro (ProofTree.relabel eq (.refl _) (.refl _) (.conjLeft checked))
    (.conjRight checked)) (.conjIntro (.conjRight arg) (.conjIntro (.conjRight (.conjRight thawed)) geometry))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
