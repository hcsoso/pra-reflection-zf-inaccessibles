import TimeTravelZF.TripAgreementProofTreeDepthLedgerPhysicalTree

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

namespace Physical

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



def equality (h : Proof Δ (boundedSame s (Facts.pt w i) (Facts.pt w j))) :
    Proof Δ (atFrame s w (joinCode 0 i j)) := by
  have root : Proof Δ (entry s (joinCode 0 i j) (Facts.pt w i) (Facts.pt w j)) :=
    .conjIntro (.impIntro (PRA.under _ h)) (.conjIntro (inactive (by decide)) (inactive (by decide)))
  exact reindex (mapTwo getDefault (.refl _) (leftField 0 _ _).symmEq)
    (mapTwo getDefault (.refl _) (rightField 0 _ _).symmEq) root

def membership (h : Proof Δ (boundedEdge s (Facts.pt w i) (Facts.pt w j))) :
    Proof Δ (atFrame s w (joinCode 1 i j)) := by
  have root : Proof Δ (entry s (joinCode 1 i j) (Facts.pt w i) (Facts.pt w j)) :=
    .conjIntro (inactive (by decide)) (.conjIntro (.impIntro (PRA.under _ h)) (inactive (by decide)))
  exact reindex (mapTwo getDefault (.refl _) (leftField 1 _ _).symmEq)
    (mapTwo getDefault (.refl _) (rightField 1 _ _).symmEq) root

def order (h : Proof Δ (boundedEdge s (Facts.pt w i) (Facts.pt w j))) :
    Proof Δ (atFrame s w (joinCode 2 i j)) := by
  have root : Proof Δ (entry s (joinCode 2 i j) (Facts.pt w i) (Facts.pt w j)) :=
    .conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ h)))
  exact reindex (mapTwo getDefault (.refl _) (leftField 2 _ _).symmEq)
    (mapTwo getDefault (.refl _) (rightField 2 _ _).symmEq) root

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (good : Proof Δ (aligned s ctx xs cs))
include old good

def lookupPair (idx : Nat) (hit : Proof Δ (mem ctx (joinCode idx i j))) :
    Proof Δ (entry s (joinCode idx i j) (Facts.pt w i) (Facts.pt w j)) := by
  have data := Store.lookup old hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have root := read (Proof.conjLeft data) (select good hit)
  exact reindex (mapTwo getDefault eq (leftField idx _ _))
    (mapTwo getDefault eq (rightField idx _ _)) (.conjLeft root)

def lookupSame (hit : Proof Δ (mem ctx (joinCode 0 i j))) :
    Proof Δ (boundedSame s (Facts.pt w i) (Facts.pt w j)) :=
  .impElim (.conjLeft (lookupPair old good 0 hit)) (headEq _ _)

def lookupMember (hit : Proof Δ (mem ctx (joinCode 1 i j))) :
    Proof Δ (boundedEdge s (Facts.pt w i) (Facts.pt w j)) :=
  .impElim (.conjLeft (.conjRight (lookupPair old good 1 hit))) (headEq _ _)

def lookupOrder (hit : Proof Δ (mem ctx (joinCode 2 i j))) :
    Proof Δ (boundedEdge s (Facts.pt w i) (Facts.pt w j)) :=
  .impElim (.conjRight (.conjRight (lookupPair old good 2 hit))) (headEq _ _)

def above (checked : Proof Δ (TreeCheck.aligned labels s ctx xs cs))
    (edge : Proof Δ (mem ctx (joinCode 2 i j))) (roof : Proof Δ (mem ctx (tagTerm 3 j))) :
    TriggerDraw.Above Δ s (Facts.pt w i) (Facts.pt w j) (point s (Facts.pt w j)) :=
  TriggerDraw.fromOrder (lookupOrder old good edge) (Facts.lookupRoof old checked roof)

end Physical
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
