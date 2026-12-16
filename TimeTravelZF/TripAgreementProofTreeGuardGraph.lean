import TimeTravelZF.TripAgreementProofTreeGuardObject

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
namespace Guard
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

open Exit (neg)
open Inputs (pick)
open Cert (sent)
open Depth (atom atomValid)
variable {arg : Term n}

/-- Use the same argument, denial and saved index as the physical return. -/
def returned (N p s log stack trees ctx ann refs cs f arg c : Term n) :=
  let t := pick ctx ann (neg f)
  let r := pick ctx refs (neg f)
  let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
  state N p (Mixed.boardFor s t) log stack trees
    (push (sourceF r) (Links.context r))
    (push (sent (origin t) arg) (Annotation.deps t))
    (push out (Env.get trees (Links.number r)))

variable (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (guard : Proof Δ (state N p s log stack trees ctx xs cs))
include old guard

def graph {j : Nat} (small : j < 5)
    (denied : Proof Δ (mem ctx (neg (tagTerm j f))))
    (safe : Proof Δ (Depth.Atomic.safe s (tagTerm j f) arg)) :
    Proof Δ (returned N p s log stack trees ctx ann refs cs (tagTerm j f) arg
      (atom y (tagTerm j f) arg)) :=
  invoke old guard denied (atomValid small) (Depth.Inspect.leaf (by omega) safe)

def plain {j : Nat} (kind : j = 0 ∨ j = 2) (arg : Term n)
    (denied : Proof Δ (mem ctx (neg (tagTerm j f)))) :
    Proof Δ (returned N p s log stack trees ctx ann refs cs (tagTerm j f) arg
      (atom y (tagTerm j f) arg)) :=
  graph old guard (by omega) denied (Depth.Atomic.other (by omega) (by omega) (by omega) (by omega))

def cover (hit : Proof Δ (mem ctx (tagTerm 3 b)))
    (denied : Proof Δ (mem ctx (neg (joinCode 1 a b)))) :
    let arg := Exit.get ctx xs (tagTerm 3 b)
    Proof Δ (returned N p s log stack trees ctx ann refs cs (joinCode 1 a b) arg
      (atom y (joinCode 1 a b) arg)) :=
  graph old guard (by decide) denied (Depth.Atomic.ofMember
    (Depth.Atomic.roof (Depth.Inspect.lookup old (.conjRight guard) hit)))

/-- Both equality rules preserve the evidence, including a possible seal. -/
def equality (hit : Proof Δ (mem ctx (tagTerm 1 b)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 1 a)))) :
    let arg := Exit.get ctx xs (tagTerm 1 b)
    Proof Δ (returned N p s log stack trees ctx ann refs cs (tagTerm 1 a) arg
      (atom y (tagTerm 1 a) arg)) :=
  graph old guard (by decide) denied (Depth.Atomic.transfer
    ⟨.refl _,fun h => h,fun h => h⟩ ((headEq _ _).eqTrans (headEq _ _).symmEq)
    (Depth.Inspect.lookup old (.conjRight guard) hit))
end Guard
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
