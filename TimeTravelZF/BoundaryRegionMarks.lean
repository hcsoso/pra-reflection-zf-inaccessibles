import TimeTravelZF.BoundaryRegionBridge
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


namespace Marks
open Inputs.Archive

def schema (k : Nat) : Formula 2 := ordinaryTarget k (.var 1) (snd (.var 0))
theorem free (k : Nat) : QuantifierFree (schema k) := .conj (.eq _ _) (.eq _ _)
theorem inst (k : Nat) (b x : Term n) :
    (schema k).subst (Travel.Agreement.ProofTree.Path.binaryArgs x b) = ordinaryTarget k b (snd x) := by
  simp only [schema,ordinaryTarget,inBoard,width,Internal.lower,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,numberSubst,Term.subst]
  all_goals rfl

def test (k : Nat) := Inputs.Test.code (schema k)
def valid (k : Nat) (b g : Term n) := Entries.allAt (test k) g b
def state (k : Nat) (b : Term n) := valid k b (companions b)

def cast (eq : Proof Δ (.eq x y)) (old : Proof Δ (ordinaryTarget k b x)) :
    Proof Δ (ordinaryTarget k b y) :=
  .conjIntro (replaceBound (.refl _) (mapOne .succ eq) (.conjLeft old))
    (replaceBound eq (.refl _) (.conjRight old))

def read (ok : Proof Δ (valid k b g)) (hit : Proof Δ (mem g x)) :
    Proof Δ (ordinaryTarget k b (snd x)) := by
  rw [← inst]
  exact (Inputs.Test.correct _ (free k)).take (Entries.get ok (Reindex.search hit))

def target (ok : Proof Δ (state k b)) (hit : Proof Δ (mem (companions b) (pair x y))) :
    Proof Δ (ordinaryTarget k b y) := cast (pairFields.right _ _) (read ok hit)

def give (h : Proof Δ (ordinaryTarget k b (snd x))) : Proof Δ (Entries.valid (test k) b x) := by
  rw [← inst] at h
  exact (Inputs.Test.correct _ (free k)).give h

def build (h : ∀ {A : Formula n} {x : Term n}, Proof (A :: Δ) (mem g x) →
    Proof (A :: Δ) (ordinaryTarget k b (snd x))) : Proof Δ (valid k b g) := by
  refine Entries.build (.impIntro (give (h ?_)))
  exact Color.slotMem (Inputs.available assumeEq)

def change (e : Proof Δ (.eq g h)) (p : Proof Δ (valid k b h)) : Proof Δ (valid k b g) :=
  (mapTwo (Inputs.check (Entries.step (test k))) (mapOne Lists.size e)
    (mapTwo .pairCode e (.refl _))).eqTrans p

def append (left : Proof Δ (valid k b g)) (right : Proof Δ (valid k b h)) :
    Proof Δ (valid k b (cat g h)) := by
  refine build ?_
  intro P x hit
  exact Color.splitCat hit (read (PRA.under _ (PRA.under P left)) assumeEq)
    (read (PRA.under _ (PRA.under P right)) assumeEq)

def extend (old : Proof Δ (valid k b g))
    (grow : ∀ {P : Formula n} {x : Term n}, Proof (P :: Δ) (inBoard k b x) →
      Proof (P :: Δ) (inBoard k u x)) : Proof Δ (valid k u g) := by
  refine build ?_
  intro P x hit
  have info := read (PRA.under P old) hit
  exact .conjIntro (grow (.conjLeft info)) (.conjRight info)

end Marks

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
