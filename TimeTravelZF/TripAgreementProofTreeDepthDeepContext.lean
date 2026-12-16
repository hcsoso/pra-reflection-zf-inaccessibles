import TimeTravelZF.TripAgreementProofTreeDepthDeepInduction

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
namespace Deep
open Cert.Vault.Correspondence (agreement)
variable {dst : Term n}


def rebuild (src : Proof Δ (valid N p s log y f x c)) (dstTree : Proof Δ (valid N p dst log w g x d))
    (same : Proof Δ (compatible f g)) (link : Proof Δ (agreement y w f g))
    (h : Proof Δ (ok c)) : Proof Δ (ok d) :=
  CompareTrees.preserve (send := false) (k := .zero) src dstTree same link (.refl _) h

def reframe (w : Term n) (old : Proof Δ (valid N p s log y f x c)) (h : Proof Δ (ok c)) :
    Proof Δ (ok (Reframe.run w c)) :=
  rebuild old (Reframe.preserve old) (formulaEq (.refl _))
    (Cert.Vault.Frozen.codeEq (Proof.conjRight (Reframe.agreesWith w y)).symmEq (.refl _)) h

def receive (old : Proof Δ (valid N p s log y g x c))
    (call : Proof Δ (Track.caller N p s log f q t r v u g y (Env.obj y))) (h : Proof Δ (ok c)) :
    Proof Δ (ok (Path.Copy.rebuildAt t v f x c (Env.obj v) u y g)) :=
  CompareTrees.preserve (send := true) (k := origin t) old (Path.Copy.receive old call)
    (Signature.reverse (.conjLeft (.conjRight call)))
    (Proof.conjLeft (Proof.conjRight (Proof.conjRight call))).symmEq (.refl _) h

def split (tree : Proof Δ (valid N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (ok c)) :
    Proof Δ (.conj (ok (lhs c)) (ok (rhs c))) :=
  .impElim (.conjLeft (.conjRight (read tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (valid N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (ok c)) :
    Proof Δ (ok (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (read tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (valid N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (ok c)) :
    Proof Δ (ok (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (read tree h)))) (headEq _ _)

def test : Program 2 :=
  (paramCourse step).apply₂ (rightCode.apply₁ (rightCode.apply₁ (.proj 0))) (.proj 1)
def aligned (ctx xs cs : Term n) := Inputs.aligned test .zero ctx xs cs

def testEq (f x c : Term n) :
    Proof Δ (.eq (.binary test (pair f (pair x c)) .zero) (value c)) := by
  let ts := Path.binaryArgs (pair f (pair x c)) .zero
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  exact binaryComp (paramCourse step) _ _ ts (Path.Copy.R (Path.Copy.R a)) (.equation (.proj 1 ts))

def empty : Proof Δ (aligned .zero .zero .zero) := Inputs.initial _ .zero

def add (old : Proof Δ (aligned ctx xs cs)) (h : Proof Δ (ok c)) :
    Proof Δ (aligned (push f ctx) (push x xs) (push c cs)) :=
  Inputs.extend old ((testEq _ _ _).eqTrans h)

def keep (old : Proof Δ (aligned ctx xs cs)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (aligned g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  Inputs.keep old sub

def select (old : Proof Δ (aligned ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (ok (pick ctx cs f)) :=
  (testEq _ _ _).symmEq.eqTrans (.conjRight (.conjRight (Inputs.select old hit)))


def atOwner (old : Proof Δ (Context.usable N p s log y f x c)) (h : Proof Δ (ok c)) :
    Proof Δ (Truth.entry y f x) :=
  Truth.reframe (Proof.conjRight (Proof.conjRight old)).symmEq (.conjLeft (read (.conjLeft old) h))

def checked (old : Proof Δ (Context.checks N p s log y ctx xs cs))
    (guard : Proof Δ (aligned ctx xs cs)) : Proof Δ (Truth.checked y ctx xs cs) := by
  refine Inputs.build (.conjLeft guard) (.conjLeft (.conjRight guard)) (.impIntro ?_)
  exact Truth.give (atOwner (Context.take (Inputs.atRow (PRA.under _ old) assumeEq))
    ((testEq _ _ _).symmEq.eqTrans (Inputs.atRow (PRA.under _ guard) assumeEq)))
end Deep
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
