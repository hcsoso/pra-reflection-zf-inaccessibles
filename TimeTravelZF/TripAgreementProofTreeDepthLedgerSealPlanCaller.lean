import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlan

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
def dataOf (out : Term n) := pointer (rhs (lhs out))
def envOf (out x : Term n) := Env.extended false (Context.owner out) (lhs x)
def pastOf (s t tape x : Term n) := Records.savedPage (Mixed.boardFor s t) tape (sealOf x)
def point (N t : Term n) := Support.point N (rep (Annotation.frame t)) (Exit.key (Annotation.frame t)) .zero
def note (N s t tape x out : Term n) :=
  moved (point N t) (pastOf s t tape x) (noteAt (dataOf out))
def dst (N s t tape x : Term n) :=
  Match.destination N (Mixed.boardFor s t) tape (sealOf x) (rep (Annotation.frame t)) (Exit.key (Annotation.frame t))

def incoming (parts : Proof Δ (SetLog.parts labels N p s log t arg out 3)) :
    let x := sent (origin t) arg
    let w := envOf out x
    let z := dataOf out
    Proof Δ (entryAt N p (Mixed.boardFor s t) log w (Env.obj w)
      (neg (insMatrix (bodyOf (Annotation.frame t)))) (denyOf x)
      (noteAt z) (refAt z) (Track.Batch.images z)) := by
  have both := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight parts)))
  have proof := Proof.conjLeft (Proof.conjLeft (Proof.conjRight both))
  exact Track.Batch.take (ProofTree.active proof)

def caller (D : Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t))))
    (lengths : Proof Δ (WidthCheck.valid (Mixed.boardFor s t)))
    (old : Proof Δ (Records.valid labels tape N p (Mixed.boardFor s t) log))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape bound (lhs (sent (origin t) arg))
      (rep (Annotation.frame t)) (sealOf (sent (origin t) arg))))
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 3)) :
    let x := sent (origin t) arg
    let w := envOf out x
    let z := dataOf out
    let u := Mixed.boardFor s t
    let l := len u (sealOf x)
    let a := note N s t tape x out
    Proof Δ (Track.caller N p (dst N s t tape x) log (sourceF (refAt z))
      (payload u x) a (refAt z) (Annotation.frame a) (shift (Track.Batch.images z) l)
      (insMatrix (bodyOf (Annotation.frame t))) w (shift (Env.obj w) l)) := by
  have entry := Match.denialLeft D lengths old guard (incoming parts)
  exact .impElim (Track.Batch.transfer (.refl _) (.refl _) (tailEq (.numeral 8) _) entry)
    (headEq _ _)

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
