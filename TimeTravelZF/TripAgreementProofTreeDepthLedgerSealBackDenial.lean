import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackInvoke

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

open Support.Check.Origin (Answer unbind second)
open Annotation (origin)

def pointerOf (out : Term n) := pointer (rhs (rhs (lhs out)))

def denialNote (N s t out : Term n) :=
  let v := Annotation.frame t
  moved (keyPoint N (rep v) (Exit.key v)) (Support.Check.earlier s v) (noteAt (pointerOf out))

def denial (data : Answer Δ N s f t r (tagTerm 10 (targetJoin a (targetJoin h (neg z)))) c b)
    (parts : Proof Δ (SetLog.triple labels N p (Mixed.boardFor s t) log (Context.owner out)
      a h (neg z) x out)) :
    let q := rep (Annotation.frame t)
    let w := LeftPlan.envOf out x
    let ptr := pointerOf out
    let note := denialNote N s t out
    Proof Δ (Track.caller N p (drawn N g s t) log (sourceF (refAt ptr))
      (no q x) note (refAt ptr) (Annotation.frame note) (Travel.shift (Track.Batch.images ptr) (shift q))
      z w (Travel.shift (Env.obj w) (shift q))) := by
  let v := Annotation.frame t
  let q := rep v
  let key := Exit.key v
  let u := Support.Check.earlier s v
  have both := Proof.conjRight (Proof.conjRight (Proof.conjRight parts))
  have proof := Proof.conjLeft (Proof.conjLeft both)
  have incoming := Track.Batch.take (ProofTree.active proof)
  have bd := second (second (unbind (withinSelf (Δ := Δ)
    (Denials.rank (tagTerm 10 (targetJoin a (targetJoin h (neg z))))))))
  have eq : Proof Δ (.eq (credit (keyPoint N q key)) N) :=
    Annotation.head (Annotation.tail (pairFields.right _ _))
  have pay := replaceBound eq.symmEq (.refl _) data.paid
  have len : Proof Δ (.eq (width u) (shift q)) := data.page.dots.width.eqTrans (twoEq _).symmEq
  have entry := Match.changeShift len (entryPaid (d := markPoint N q key) (v := keyPoint N q key)
    (j := Support.inc q) (z := Support.inc (Support.inc q)) incoming pay bd)
  apply Track.drawCaller (seedAt N g s t) .one
  exact .impElim (Track.Batch.transfer (.refl _) (.refl _) (tailEq (.numeral 8) _) entry) (headEq _ _)

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
