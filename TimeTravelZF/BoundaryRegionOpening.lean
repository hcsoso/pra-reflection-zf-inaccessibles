import TimeTravelZF.BoundaryRegionSaturate
import TimeTravelZF.BoundaryIdentityOpening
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


open Inputs.Archive

theorem orderedSeed (k : Nat) {i j : Nat} (h : (i,j) ∈ (Machine.table k).down) :
    i < j ∧ j < k := by
  refine ⟨GraphFacts.down_elim (R := fun u v => u < v) (fun p q => Nat.lt_trans p q) ?_ h,
    (GraphFacts.down_bounds h).2⟩
  intro a b x y edge left right
  obtain ⟨_,rfl⟩ := Identity.diagonalSeed k left
  obtain ⟨_,rfl⟩ := Identity.diagonalSeed k right
  have auto := GraphFacts.mem_select.mp edge
  have ha : a < k := auto.1
  have hy : y < k := auto.2.1
  have test := auto.2.2
  simp [Board.level,ha,hy,Nat.not_le.mpr hy] at test
  exact test

def fixedEdge (b : Term n) (hj : Proof Δ (slotBound k j))
    (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    Proof Δ (ordered k b i j) := by
  have hi : Proof Δ (slotBound k i) := extendBound (withinPrev hj) lt
  exact .conjIntro (within b hi) (.conjIntro (within b hj)
    (replaceBound (fixedHeight true b hj).symmEq (levelAt b hi).symmEq lt))

def orderedList (k : Nat) (b N : Term n) (es : Dots.Edges)
    (ord : ∀ {i j : Nat}, (i,j) ∈ es → i < j ∧ j < k) :
    Proof Δ (valid k b (.unary (Machine.edges es) N)) := by
  let xs : Fin 1 → Term n := Fin.cases N Fin.elim0
  cases es with
  | nil => exact change (numeralEquation xs 0) (Entries.nil _ _)
  | cons e es =>
    obtain ⟨i,j⟩ := e
    obtain ⟨lt,hj⟩ := ord (List.mem_cons_self ..)
    have tail : Proof Δ (valid k b (.unary (Machine.edges es) N)) :=
      orderedList k b N es (fun h => ord (List.mem_cons_of_mem _ h))
    have head := binaryComp (Δ := Δ) .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs j)
    have list := binaryComp (Δ := Δ) .nodeCode _ (Machine.edges es) xs head (.refl _)
    refine change list (build ?_)
    intro P x y hit
    refine splitMem hit (.impIntro ?_) (.impIntro ?_)
    · have eq : Proof (Formula.eq (pair (.numeral i) (.numeral j)) (pair x y) :: P :: Δ)
          (.eq (pair x y) (pair (.numeral i) (.numeral j))) := Proof.symmEq assumeEq
      exact cast ((leftField eq).symmEq.eqTrans (pairFields.left _ _))
        ((rightField eq).symmEq.eqTrans (pairFields.right _ _))
        (fixedEdge (k := k) (i := .numeral i) (j := .numeral j) b
          (Raise.numeralLe (j+1) k hj) (Raise.numeralLe (i+1) j lt))
    · exact read (PRA.under _ (PRA.under _ tail)) assumeEq

def initial (k : Nat) (N : Term n) : Proof Δ (board k (opening k N)) := by
  have graph : Proof Δ (.eq (parts (opening k N)) (Permanent.table k (.unary .succ N))) :=
    leftField (pairFields.right _ _)
  exact change (rightField graph) (orderedList k _ _ _ (orderedSeed k))

def initialInPRA (k : Nat) : Proof (n := 0) [] (.all (board k (opening k (.var 0)))) :=
  .allIntro (initial k _)

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
