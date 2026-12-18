import TimeTravelZF.BoundaryRegionLabel
import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydRead
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Region
open Travel.Agreement.ProofTree.Depth

open Inputs.Archive Inputs.Archive.Links


def ordered (k : Nat) (b x y : Term n) :=
  Formula.conj (inBoard k b x) (.conj (inBoard k b y) (Internal.lower (cap k b y) (level k b x)))

def compose (one : Proof Δ (ordered k b x y)) (two : Proof Δ (ordered k b y z)) :
    Proof Δ (ordered k b x z) := by
  have mid := Proof.conjRight (heights (Proof.conjLeft two))
  exact .conjIntro (.conjLeft one) (.conjIntro (.conjLeft (.conjRight two))
    (extendBound (.conjRight (.conjRight two)) (extendBound mid (.conjRight (.conjRight one)))))

def schema (k : Nat) : Formula 2 := ordered k (.var 1) (fst (.var 0)) (snd (.var 0))
theorem free (k : Nat) : QuantifierFree (schema k) := .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
theorem inst (k : Nat) (b x : Term n) :
    (schema k).subst (Travel.Agreement.ProofTree.Path.binaryArgs x b) = ordered k b (fst x) (snd x) := by
  simp only [ite_true,schema,ordered,inBoard,width,Internal.lower,cap,level,readHeight,Identity.atDot,
    Identity.project,Identity.fixed,Identity.label,pair,fst,snd,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  all_goals rfl

def test (k : Nat) := Inputs.Test.code (schema k)
def valid (k : Nat) (b g : Term n) := Entries.allAt (test k) g b

def cast (l : Proof Δ (.eq i x)) (r : Proof Δ (.eq j y))
    (row : Proof Δ (ordered k b i j)) : Proof Δ (ordered k b x y) := by
  have raw := mapTwo (Machine.ordinary k) (.refl b) r
  have data := mapOne .pred raw
  have detail := mapOne .rightCode data
  have label := mapTwo .pairCode (mapOne .succ (mapTwo .pairCode (mapOne .leftCode data)
    (mapOne .leftCode detail))) (mapTwo .pairCode (mapOne .leftCode (mapOne .rightCode detail))
    (.refl (.zero : Term n)))
  have fixed := mapTwo .pairCode (.refl (.zero : Term n)) (mapTwo .pairCode r (.refl (.zero : Term n)))
  have dot := mapThree .ifZero raw fixed label
  have head := mapOne .leftCode dot
  have capEq := mapThree .ifZero head (mapOne .leftCode (mapOne .rightCode dot))
    (mapOne .leftCode (mapOne .pred head))
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ l) (.conjLeft row))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ r) (.conjLeft (.conjRight row)))
      (replaceBound capEq (mapTwo (Machine.level k) (.refl _) l) (.conjRight (.conjRight row))))

def read (ok : Proof Δ (valid k b g)) (hit : Proof Δ (Ledger.Floyd.link g x y)) :
    Proof Δ (ordered k b x y) := by
  have row : Proof Δ ((schema k).subst (Travel.Agreement.ProofTree.Path.binaryArgs (pair x y) b)) := (Inputs.Test.correct _ (free k)).take (Entries.get ok (Reindex.search hit))
  rw [inst] at row
  exact cast (pairFields.left _ _) (pairFields.right _ _) row

def give (h : Proof Δ (ordered k b (fst x) (snd x))) : Proof Δ (Entries.valid (test k) b x) := by
  rw [← inst] at h
  exact (Inputs.Test.correct _ (free k)).give h

def build (h : ∀ {A : Formula n} {i j : Term n}, Proof (A :: Δ) (Ledger.Floyd.link g i j) →
    Proof (A :: Δ) (ordered k b i j)) : Proof Δ (valid k b g) := by
  refine Entries.build (.impIntro (give (h ?_)))
  exact (mapTwo Lists.member (.refl _) (PairRange.allPairs _)).eqTrans (Color.slotMem (Inputs.available assumeEq))

def change (e : Proof Δ (.eq g h)) (p : Proof Δ (valid k b h)) : Proof Δ (valid k b g) :=
  (mapTwo (Inputs.check (Entries.step (test k))) (mapOne Lists.size e)
    (mapTwo .pairCode e (.refl _))).eqTrans p

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
