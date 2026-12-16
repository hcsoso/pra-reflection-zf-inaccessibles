import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanCompose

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
namespace Seal.LeftPlan
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
variable {arg out tape bound e : Term n}

open Cert (sent)

variable {m : Term n}

def retarget (call : Proof Δ (Track.caller N p (result s a d u v k z) log f b t r w m g y q))
    (data : Proof Δ (connected labels tape bound N p (result s a d u v k z) log y g q h x c)) :
    Proof Δ (Track.caller N p (result s a d u v k z) log f b t r w m h
      (Context.owner c) (Env.obj (Context.owner c))) := by
  have paired := Proof.conjRight (Proof.conjRight data)
  have eq := (Proof.conjLeft paired).symmEq
  have saved := Proof.conjRight paired
  have orig := Proof.conjRight call
  have walk := compose (Proof.conjRight (Proof.conjRight orig)) (Proof.conjRight saved)
  have num := (Proof.conjLeft (Proof.conjRight orig)).eqTrans
    (Cert.Vault.Frozen.codeEq (Proof.conjLeft saved) eq)
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft orig) (Links.formulaEq eq))
    (.conjIntro num walk))

def frozenCaller (D : Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t))))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) (tag : Proof Δ (SetLog.tag t 3))
    (archive : Proof Δ (pages labels tape N p (Mixed.boardFor s t) log))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape bound (lhs (sent (origin t) arg))
      (rep (Annotation.frame t)) (sealOf (sent (origin t) arg))))
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 3)) :
    let x := sent (origin t) arg
    let u := Mixed.boardFor s t
    let e := sealOf x
    let a := note N s t tape x out
    let z := dataOf out
    let y := Context.owner (Records.savedTree u tape e)
    Proof Δ (Track.caller N p (dst N s t tape x) log (sourceF (refAt z))
      (payload u x) a (refAt z) (Annotation.frame a) (shift (Track.Batch.images z) (len u e))
      (Records.savedFormula u tape e) y (Env.obj y)) :=
  retarget (caller D (Pages.lengths archive) (Pages.records archive) guard parts)
    (argument D zero tag archive guard parts)

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
