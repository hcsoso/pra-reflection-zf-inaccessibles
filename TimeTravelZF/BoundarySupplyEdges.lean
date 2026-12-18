import TimeTravelZF.BoundarySupplyResume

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

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}

def state (k : Nat) (ar u b q : Term n) := paged ar k (Merge.output k u b q)

def sizeEq (k : Nat) (ar u b q : Term n) :
    Proof Δ (.eq (Travel.Birth.count (state k ar u b q)) (width k (joined k u b q))) :=
  (Prefix.Check.countEq ar _ _).eqTrans (postWidth _ _ _ _).symmEq

def diagramEq (k : Nat) (ar u b q : Term n) :
    let dst := joined k u b q
    Proof Δ (.eq (Travel.Birth.diagram (state k ar u b q))
      (sat (width k dst) (glued k u b q) (cat (arrowsAt k u b q) (automatic k dst)))) :=
  (Prefix.Check.graphEq ar _ _).eqTrans
    ((Merge.diagramEq _ _ _ _).eqTrans (Permanent.closeEq _ _ _ _))

def physical (k : Nat) (ar u b q : Term n) :
    Proof Δ (Ledger.Floyd.physical (state k ar u b q)) :=
  Ledger.Floyd.physicalAt (sizeEq _ _ _ _ _) (diagramEq _ _ _ _ _)

def diagonal (k : Nat) (ar u b q : Term n) :
    Travel.Agreement.ProofTree.Depth.Diagonal Δ (state k ar u b q) := by
  intro x hx
  have h := changeMem (mapOne .leftCode (diagramEq k ar u b q))
    (Grid.reflexive _ _ (replaceBound (sizeEq k ar u b q) (.refl _) hx))
  exact .conjIntro hx (.conjIntro hx (.conjIntro h h))

def arrow (ar : Term n) (hx : Proof Δ (inBoard k (joined k u b q) x))
    (hy : Proof Δ (inBoard k (joined k u b q) y))
    (hit : Proof Δ (mem (arrowsAt k u b q) (pair x y))) :
    Proof Δ (boundedEdge (state k ar u b q) x y) := by
  have eq := (sizeEq (Δ := Δ) k ar u b q).symmEq
  exact .conjIntro (replaceBound eq (.refl _) hx) (.conjIntro (replaceBound eq (.refl _) hy)
    (changeMem (mapOne .rightCode (diagramEq k ar u b q)) (downKeep _ hx hy (catLeft _ hit))))

def reindex (ex : Proof Δ (.eq x a)) (ey : Proof Δ (.eq y d))
    (old : Proof Δ (boundedEdge s x y)) : Proof Δ (boundedEdge s a d) :=
  .conjIntro (replaceBound (.refl _) (mapOne .succ ex) (.conjLeft old))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ ey) (.conjLeft (.conjRight old)))
      ((mapTwo Lists.member (.refl _) (mapTwo .pairCode ex.symmEq ey.symmEq)).eqTrans
        (.conjRight (.conjRight old))))

def copyEdge (u q : Term n) (old : Proof Δ (boundedEdge (paged ar k b) x y)) :
    Proof Δ (boundedEdge (state k ar u b q) (image k u x) (image k u y)) := by
  have len := Prefix.Check.countEq (Δ := Δ) ar k b
  have hx := replaceBound len (.refl _) (Proof.conjLeft old)
  have hy := replaceBound len (.refl _) (Proof.conjLeft (Proof.conjRight old))
  have hit := changeMem (mapOne .rightCode (Prefix.Check.graphEq ar k b).symmEq)
    (Proof.conjRight (Proof.conjRight old))
  exact arrow ar (rightBound u q hx) (rightBound u q hy) (rightArrow k u q hit)

def keepEdge (ar b q : Term n) (hx : Proof Δ (inBoard k u x)) (hy : Proof Δ (inBoard k u y))
    (hit : Proof Δ (mem (down u) (pair x y))) :
    Proof Δ (boundedEdge (state k ar u b q) x y) :=
  arrow ar (leftBound b q hx) (leftBound b q hy) (leftArrow k b q hit)

def guarded (ar a d v j : Term n) (hx : Proof Δ (inBoard k u x)) (hz : Proof Δ (inBoard k b z))
    (le : Proof Δ (Internal.lower (level k b z) (level k u x))) :
    Proof Δ (boundedEdge (state k ar u b (Travel.fields a d v j z)) x (image k u z)) :=
  Prefix.Check.edge ar (stayed _ _ hx) (moved _ _ hz) (Merge.bridge a d v j hx hz le)

def copyTag (u q : Term n) (hx : Proof Δ (inBoard k b x))
    (old : Proof Δ (Ledger.tagged L (paged ar k b) x r)) :
    Proof Δ (Ledger.tagged L (state k ar u b q) (image k u x) r) := by
  have hy := moved u q hx
  have same := Identity.intro hx hy (Identity.copied u q hx)
  exact Ledger.moveTag (Projection.related (Prefix.Check.dotsEq ar _ _)
    (Prefix.Check.dotsEq ar _ _) hx hy same) old

end Paste
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
