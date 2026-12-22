import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstance

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


def value (w t : Term n) := Term.binary numberValue t (Env.nums w)
def ready (A t : Term n) := Formula.conj (NumberLift.fixed A) (NumberLift.term t)
def seed (w t : Term n) := pair (size (Env.nums w)) t

structure Scheme where
  formulaP : Program 3
  action : Related.Shift
  beginAt : ∀ {n : Nat} {Δ : List (Formula n)} {A t w y : Term n},
    Proof Δ (ready A t) → Proof Δ (ProofTree.Context.equalEnv w y) →
    Proof Δ (Related.link action.code (seed w t) .zero (Env.extended true w (value w t)) A y
      (Term.ternary formulaP A .zero t))

def Scheme.form (R : Scheme) (A d t : Term n) := Term.ternary R.formulaP A d t


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
