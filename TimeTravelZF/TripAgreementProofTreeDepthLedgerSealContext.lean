import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealStay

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

namespace Seal
variable {tape bound e yes : Term n}
variable {dst more limit : Term n}

namespace Tree

def test : Program 2 :=
  (paramCourse step).apply₂ (rightCode.apply₁ (rightCode.apply₁ (.proj 0))) (.proj 1)
def aligned (labels tape bound s ctx xs cs : Term n) := Inputs.aligned test (pair (pair labels tape) (pair bound s)) ctx xs cs

def testEq (labels tape bound s f x c : Term n) :
    Proof Δ (.eq (.binary test (pair f (pair x c)) (pair (pair labels tape) (pair bound s))) (value labels tape bound s c)) := by
  let ts := Path.binaryArgs (pair f (pair x c)) (pair (pair labels tape) (pair bound s))
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  exact binaryComp (paramCourse step) _ _ ts (Path.Copy.R (Path.Copy.R a)) (.equation (.proj 1 ts))

def empty (labels tape bound s : Term n) : Proof Δ (aligned labels tape bound s .zero .zero .zero) := Inputs.initial _ _

def add (old : Proof Δ (aligned labels tape bound s ctx xs cs)) (h : Proof Δ (ok labels tape bound s c)) :
    Proof Δ (aligned labels tape bound s (push f ctx) (push x xs) (push c cs)) :=
  Inputs.extend old ((testEq _ _ _ _ _ _ _).eqTrans h)

def keep (old : Proof Δ (aligned labels tape bound s ctx xs cs)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (aligned labels tape bound s g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  Inputs.keep old sub

def select (old : Proof Δ (aligned labels tape bound s ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (ok labels tape bound s (pick ctx cs f)) :=
  (testEq _ _ _ _ _ _ _).symmEq.eqTrans (.conjRight (.conjRight (Inputs.select old hit)))



end Tree

namespace Keep
def rows (D : Stay.Prefix (rise s) (rise dst)) (E : Extends (rise labels) (rise next))
    (B : Directed (rise s) (rise dst)) (T : Extends (rise tape) (rise more))
    (lt : Proof Δ (Internal.lower limit bound))
    (old : Proof Δ (Context.checks N p s log y ctx xs cs)) (sync : Proof Δ (Stay.synced labels s))
    (facts : Proof Δ (TreeCheck.aligned labels s ctx xs cs))
    (guard : Proof Δ (Tree.aligned labels tape bound s ctx xs cs)) :
    Proof Δ (Tree.aligned next more limit dst ctx xs cs) := by
  refine Inputs.build (.conjLeft guard) (.conjLeft (.conjRight guard)) (.impIntro ?_)
  refine (Tree.testEq _ _ _ _ _ _ _).eqTrans (preserve D E B T
    (.conjLeft (Context.take (Inputs.atRow (PRA.under _ old) assumeEq)))
    (.conjIntro (PRA.under _ sync) (.conjIntro (PRA.under _ lt) ?_))
    ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ facts) assumeEq)))
  exact (Tree.testEq _ _ _ _ _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ guard) assumeEq)

def resume (a d v j z : Term n)
    (old : Proof Δ (Context.checks N p (view s u) log y ctx xs cs))
    (sync : Proof Δ (Stay.synced labels (view s u)))
    (facts : Proof Δ (TreeCheck.aligned labels (view s u) ctx xs cs))
    (h : Proof Δ (Tree.aligned labels tape bound (view s u) ctx xs cs)) :
    Proof Δ (Tree.aligned labels tape bound (result s a d u v j z) ctx xs cs) := by
  refine rows ?_ (fun h => h) ?_ (fun h => h) (fitOfGap (addZero _)) old sync facts h
  · rw [Cert.riseView,Cert.riseResult]
    exact Stay.restore _ _ _ _ _ _ _
  · rw [Cert.riseView,Cert.riseResult]
    exact Track.Batch.thaw _ _ _ _ _ _ _

end Keep
end Seal
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
