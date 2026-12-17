import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackDenial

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

open Support.Check.Origin (Side rightHole colHole Answer colMatrix)
open Support.Check.Scope (bodyOf)
open Annotation (origin)

def runRight (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (tag : Proof Δ (SetLog.tag t 4))
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r
      (rightHole (bodyOf (Annotation.frame t))))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 4)) :
    let N := (source driver).budget p
    let x := Cert.sent (origin t) arg
    let u := denialNote N s t out
    Synced Δ driver p (.unary .succ (.unary .succ i)) (Mixed.traceFor (drawnHistory N g s t) u)
      (Mixed.boardFor (drawn N g s t) u)
      (Exit.next (tableAt p) (Mixed.frameFor u) (Annotation.deps u)
        (freshSeal N s t x) (origin u)) := by
  have call := denial (g := g) data.reply (Proof.conjRight parts)
  have board := LeftPlan.Pages.board (Proof.conjRight (Proof.conjRight (Proof.conjLeft full)))
  exact invokeRight old tag data.reply board (Track.currentTicket call)

def collectionTicket
    (data : Answer Δ N s (sourceF r) t r
      (colHole (fst (bodyOf (Annotation.frame t))) (snd (bodyOf (Annotation.frame t))))
      (snd (bodyOf (Annotation.frame t))) .one)
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 5)) :
    let d := colMatrix (snd (bodyOf (Annotation.frame t)))
    Proof Δ (Mixed.ticket N p (drawn N g s t)
      (tagTerm 10 (targetJoin (joinCode 1 .zero (.numeral 2)) d))
      (no (rep (Annotation.frame t)) (Cert.sent (origin t) arg)) (denialNote N s t out)) :=
  Track.currentTicket (denial data (Proof.conjRight parts))

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
