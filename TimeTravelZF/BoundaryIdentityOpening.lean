import TimeTravelZF.BoundaryIdentityInduction
import TimeTravelZF.RaiseMaps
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

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

open Travel.Inputs.Archive

theorem diagonalSeed (k : Nat) {i j : Nat} (h : (i,j) ∈ (Machine.table k).same) :
    i < k ∧ i = j :=
  ⟨(GraphFacts.same_bounds h).1, GraphFacts.same_labels id (by intros; contradiction) h⟩

def diagonalList (k : Nat) (b N : Term n) (es : Dots.Edges)
    (diag : ∀ {i j : Nat}, (i,j) ∈ es → i < k ∧ i = j) :
    Proof Δ (good k b (.unary (Machine.edges es) N)) := by
  let xs : Fin 1 → Term n := Fin.cases N Fin.elim0
  cases es with
  | nil => exact Color.change (numeralEquation xs 0) (Entries.nil _ _)
  | cons e es =>
    obtain ⟨i,j⟩ := e
    obtain ⟨lt,rfl⟩ := diag (List.mem_cons_self ..)
    have tail : Proof Δ (good k b (.unary (Machine.edges es) N)) :=
      diagonalList k b N es (fun h => diag (List.mem_cons_of_mem _ h))
    have head := binaryComp (Δ := Δ) .pairCode _ _ xs (numeralEquation xs i) (numeralEquation xs i)
    have list := binaryComp (Δ := Δ) .nodeCode _ (Machine.edges es) xs head (.refl _)
    refine Color.change list (Color.build ?_)
    intro P x y hit
    refine splitMem hit (.impIntro ?_) (.impIntro ?_)
    · have eq : Proof (Formula.eq (pair (.numeral i) (.numeral i)) (pair x y) :: P :: Δ)
          (.eq (pair x y) (pair (.numeral i) (.numeral i))) := Proof.symmEq assumeEq
      have bound := replaceBound (countEq (Δ := Formula.eq (pair (.numeral i) (.numeral i)) (pair x y) :: P :: Δ) k b).symmEq (.refl _)
        (within b (k := k) (i := .numeral i) (Raise.numeralLe (i+1) k lt))
      exact Color.cast ((leftField eq).symmEq.eqTrans (pairFields.left _ _))
        ((rightField eq).symmEq.eqTrans (pairFields.right _ _))
        (.conjIntro bound (.conjIntro bound (Ledger.reflex _ (.refl _))))
    · exact Color.pairRead (PRA.under _ (PRA.under _ tail)) assumeEq

def initial (k : Nat) (N : Term n) : Proof Δ (state k .zero (opening k N)) := by
  let b := opening k N
  have graph : Proof Δ (.eq (parts b) (Permanent.table k (.unary .succ N))) :=
    leftField (pairFields.right _ _)
  have ok : Proof Δ (coherent k b) := Color.change (leftField graph)
    (diagonalList k b _ _ (diagonalSeed k))
  refine .conjIntro (.conjIntro ok (Picture.collect ?_)) (Entries.nil _ _)
  intro P a hit
  exact .absurd (.impElim (nilFalse a) (changeMem (pairFields.left _ _).symmEq hit))

def twoRoofs (k : Nat) (N i : Term n) :
    Proof Δ (state k (pages k N i) (Permanent.second k N i)) :=
  roofs (.unary .succ N) i (initial k N) 2

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
