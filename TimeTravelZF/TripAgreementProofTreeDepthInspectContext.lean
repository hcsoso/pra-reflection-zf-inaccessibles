import TimeTravelZF.TripAgreementProofTreeDepthInspectRules
import TimeTravelZF.TripAgreementProofTreeDepthTrail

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

namespace Inspect
def test : Program 2 :=
  (paramCourse step).apply₂ (rightCode.apply₁ (rightCode.apply₁ (.proj 0))) (.proj 1)
def aligned (s ctx xs cs : Term n) := Inputs.aligned test s ctx xs cs

def testEq (s f x c : Term n) :
    Proof Δ (.eq (.binary test (pair f (pair x c)) s) (value s c)) := by
  let ts := Path.binaryArgs (pair f (pair x c)) s
  have a : Proof Δ (.eq (.app (.proj 0) ts) (pair f (pair x c))) := .equation (.proj 0 ts)
  exact binaryComp (paramCourse step) _ _ ts (Path.Copy.R (Path.Copy.R a)) (.equation (.proj 1 ts))

def empty (s : Term n) : Proof Δ (aligned s .zero .zero .zero) := Inputs.initial _ _

def add (old : Proof Δ (aligned s ctx xs cs)) (h : Proof Δ (ok s c)) :
    Proof Δ (aligned s (push f ctx) (push x xs) (push c cs)) :=
  Inputs.extend old ((testEq _ _ _ _).eqTrans h)

def keep (old : Proof Δ (aligned s ctx xs cs)) (sub : Proof Δ (Travel.sub g ctx)) :
    Proof Δ (aligned s g (Reindex.subset ctx g xs) (Reindex.subset ctx g cs)) :=
  Inputs.keep old sub

def select (old : Proof Δ (aligned s ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (ok s (pick ctx cs f)) :=
  (testEq _ _ _ _).symmEq.eqTrans (.conjRight (.conjRight (Inputs.select old hit)))

def lookup (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (guard : Proof Δ (aligned s ctx xs cs)) (hit : Proof Δ (mem ctx f)) :
    Proof Δ (Atomic.safe s f (Exit.get ctx xs f)) :=
  .conjLeft (read (.conjLeft (Store.lookup old hit)) (select guard hit))

def bankStart (N s g w : Term n) :
    Proof Δ (ok (Multi.bankBoard N s g) (bankProof w (count s))) :=
  object (leaf (by decide) (Atomic.ofBank (Bank.start N s g)))

def roofStart (N s g w a b : Term n) :
    Proof Δ (ok (Reindex.board N g s) (roofProof w a b (count s))) :=
  object (combine (leaf (by decide) (Atomic.ofRoof (Row.certify
    (Env.extend (.conjLeft (roofSelf N s g)) (Env.emptyLive (extendBound (.conjLeft (roofSelf N s g)) (incBound (fitOfGap (zeroAdd _)))))))))
    (combine (leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))
      (leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))))

def bankRead (h : Proof Δ (Row.slots (count s) x)) :
    Proof Δ (ok s (Row.bankTree w b x)) :=
  number (leaf (by decide) (Atomic.ofRow (Row.readSlots h)))

def rowRead (h : Proof Δ (Row.slots (count s) x)) :
    Proof Δ (ok s (Row.downTree w b a x)) :=
  number (combine (leaf (by decide) (Atomic.other (by decide) (by decide) (by decide) (by decide)))
    (leaf (by decide) (Atomic.ofRow (Row.readSlots h))))

def smaller (k : Term n) (h : Proof Δ (Row.slots (count s) x)) :
    Proof Δ (ok s (Row.smallerTree w a b k x)) :=
  object (combine (leaf (by decide) (Atomic.ofMember (.conjLeft (Row.smallerSlots k h))))
    (leaf (by decide) (Atomic.ofRow (.conjRight (Row.smallerSlots k h)))))

def supply (N k : Term n) (h : Proof Δ (Bank.safe s x)) :
    Proof Δ (ok (output N s (Bank.base x) (.unary .succ k))
      (Bank.bodyTree w a b (count s) k x)) :=
  object (combine (leaf (by decide) (Atomic.ofMember (.conjLeft (Bank.issuedSlots N k h))))
    (leaf (by decide) (Atomic.ofRow (.conjRight (Bank.issuedSlots N k h)))))
end Inspect
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
