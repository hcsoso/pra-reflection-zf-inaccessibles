import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanLogical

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

namespace Seal.Graph
variable {tape bound : Term n}

def move (left : Proof Δ (.eq i a)) (right : Proof Δ (.eq j b))
    (h : Proof Δ (requiredAt labels tape bound s i j x)) :
    Proof Δ (requiredAt labels tape bound s a b x) := by
  have pt := mapTwo getDefault (Proof.refl (dots s)) right
  have name := mapTwo getDefault (Proof.refl labels) (mapOne .leftCode (mapOne .rightCode pt))
  refine mapAt (mapOne .leftCode pt) name h ?_
  intro A B data
  exact reindex (PRA.under A (PRA.under B left)) (PRA.under A (PRA.under B right)) (.refl _) data

def lookup (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (good : Proof Δ (Tree.aligned labels tape bound s ctx xs cs))
    (hit : Proof Δ (mem ctx (joinCode 1 i j))) :
    Proof Δ (requiredAt labels tape bound s (Facts.pt w i) (Facts.pt w j)
      (Exit.get ctx xs (joinCode 1 i j))) := by
  have data := Store.lookup old hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have root := Tree.read (Proof.conjLeft data) (Tree.select good hit)
  exact move (mapTwo getDefault eq (leftField 1 _ _))
    (mapTwo getDefault eq (rightField 1 _ _)) (.impElim (.conjLeft root) (headEq _ _))

def emit (h : Proof Δ (requiredAt labels tape bound s (Facts.pt w i) (Facts.pt w j) x)) :
    Proof Δ (Tree.ok labels tape bound s (atom w (joinCode 1 i j) x)) := by
  have same := Proof.refl (Δ := Δ) (Env.obj w)
  have k := move (mapTwo getDefault same (leftField 1 i j).symmEq)
    (mapTwo getDefault same (rightField 1 i j).symmEq) h
  exact Tree.leaf (by decide) (.impIntro (PRA.under _ k))

def reverseEq (board : Proof Δ (Floyd.physical s)) (h : Proof Δ (boundedSame s i j)) :
    Proof Δ (agrees s j i) := by
  have r := Floyd.Symmetry.reverse (.conjLeft (.conjRight board)) h
  exact .conjIntro (.conjLeft r) (.conjIntro (.conjLeft h)
    (.conjIntro (.conjRight (.conjRight r)) (.conjRight (.conjRight h))))

def roof (h : Proof Δ (.eq (flagAt s (Facts.pt w j)) .one)) :
    Proof Δ (Tree.ok labels tape bound s (atom w (joinCode 1 i j) x)) :=
  emit (.impIntro (.absurd (.impElim (.succNotZero .zero)
    ((PRA.under _ h.symmEq).eqTrans assumeEq))))

end Seal.Graph
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
