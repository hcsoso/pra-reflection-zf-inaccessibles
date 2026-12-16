import TimeTravelZF.TripAgreementProofTreeDepthLedgerStay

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

namespace TreeCheck
def test : Program 2 :=
  (paramCourse step).apply₂ (rightCode.apply₁ (rightCode.apply₁ (.proj 0))) (.proj 1)
def aligned (labels s ctx xs cs : Term n) := Inputs.aligned test (pair labels s) ctx xs cs

def testEq (labels s f x c : Term n) :
    Proof Δ (.eq (.binary test (pair f (pair x c)) (pair labels s)) (value labels s c)) := by
  let ts := Path.binaryArgs (pair f (pair x c)) (pair labels s)
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  exact binaryComp (paramCourse step) _ _ ts (Path.Copy.R (Path.Copy.R a)) (.equation (.proj 1 ts))

def empty (labels s : Term n) : Proof Δ (aligned labels s .zero .zero .zero) := Inputs.initial _ _

def add (old : Proof Δ (aligned labels s ctx xs cs)) (h : Proof Δ (ok labels s c)) :
    Proof Δ (aligned labels s (push f ctx) (push x xs) (push c cs)) :=
  Inputs.extend old ((testEq _ _ _ _ _).eqTrans h)

def keep (old : Proof Δ (aligned labels s ctx xs cs)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (aligned labels s g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  Inputs.keep old sub

def select (old : Proof Δ (aligned labels s ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (ok labels s (pick ctx cs f)) :=
  (testEq _ _ _ _ _).symmEq.eqTrans (.conjRight (.conjRight (Inputs.select old hit)))


end TreeCheck
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
