import TimeTravelZF.TripAgreementProofTreeDepthLedgerPairs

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

namespace Facts

def changeEq (l : Proof Δ (.eq i a)) (r : Proof Δ (.eq j b))
    (h : Proof Δ (equalPoints s i j)) : Proof Δ (equalPoints s a b) :=
  transportEq (reflex s l) (reflex s r)
    (replaceBound (.refl _) (mapOne .succ l) (.conjLeft h))
    (replaceBound (.refl _) (mapOne .succ r) (.conjLeft (.conjRight h))) h

def eqEntry (x : Term n) (h : Proof Δ (equalPoints s (pt w i) (pt w j))) :
    Proof Δ (entry labels s w (joinCode 0 i j) x) := by
  have l := mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (leftField 0 i j).symmEq
  have r := mapTwo getDefault (Proof.refl (Δ := Δ) (Env.obj w)) (rightField 0 i j).symmEq
  exact .conjIntro (.impIntro (PRA.under _ (changeEq l r h)))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

variable (old : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
include old

def deniedPair {idx : Nat} (lo : idx ≤ 2) (denied : Proof Δ (mem ctx (neg (joinCode idx i j)))) :
    Proof Δ (.conj (live s (pt w i)) (live s (pt w j))) := by
  have D := Context.call (Context.select (Store.current old) denied)
  have cmp := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight D)))
  have pts := pairPoints lo cmp ((Proof.conjLeft (ObjectWalk.expose cmp)).eqTrans (headEq _ _))
  exact .conjIntro
    (replaceBound (.refl _) (mapOne .succ (mapTwo getDefault (.refl _) (leftField idx i j)))
      (.conjLeft (.conjRight (.conjLeft pts))))
    (replaceBound (.refl _) (mapOne .succ (mapTwo getDefault (.refl _) (rightField idx i j)))
      (.conjLeft (.conjRight (.conjRight pts))))

variable (ok : Proof Δ (TreeCheck.aligned labels s ctx xs cs))
include ok

def lookupEq (hit : Proof Δ (mem ctx (joinCode 0 i j))) :
    Proof Δ (equalPoints s (pt w i) (pt w j)) := by
  have data := Store.lookup old hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have root := TreeCheck.read (Proof.conjLeft data) (TreeCheck.select ok hit)
  have h := Proof.impElim (Proof.conjLeft (Proof.conjLeft root)) (headEq _ _)
  exact changeEq (mapTwo getDefault eq (leftField 0 _ _)) (mapTwo getDefault eq (rightField 0 _ _)) h

def lookupRoof (hit : Proof Δ (mem ctx (tagTerm 3 i))) : Proof Δ (ceiling s (pt w i)) := by
  have data := Store.lookup old hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have root := Proof.conjLeft (TreeCheck.read (Proof.conjLeft data) (TreeCheck.select ok hit))
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight root))) (headEq _ _)
  have addr := mapTwo getDefault eq (tailEq (.numeral 3) i)
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ addr) (.conjLeft h))
    ((Proof.conjLeft (reflex s addr)).symmEq.eqTrans (.conjRight h))
end Facts

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
