import TimeTravelZF.BoundaryRegionMarks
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

def initial (k : Nat) (N : Term n) : Proof Δ (state k (opening k N)) :=
  change (leftField (rightField (pairFields.right _ _))) (Entries.nil _ _)

def newMarks (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (valid k (afterBirth k N p b c (tag i f e)) (marks k N p b c (tag i f e))) := by
  let ys := triple N (pair p b) (pair c (tag i f e))
  let T := Formula.eq (.app (Machine.markTest k) ys) .one
  refine Orient.split T ?_ ?_
  · have yes : Proof (T :: Δ) T := assumeEq
    have st : Proof (T :: Δ) (.eq (.app (.proj 1) ys) (pair p b)) := .equation (.proj 1 ys)
    have w := unaryComp (Machine.width k) _ ys (Target.right st)
    have last := unaryComp .pred _ ys w
    have eq : Proof (T :: Δ) (.eq (marks k N p b c (tag i f e))
        (cell (pair (.unary .pred (width k b)) (width k b)) .zero)) :=
      Orient.selectYes yes (binaryComp .nodeCode _ _ ys
        (binaryComp .pairCode _ _ ys last w) (numeralEquation ys 0))
    refine change eq (build ?_)
    intro P x hit
    refine splitMem hit (.impIntro ?_) (.impIntro ?_)
    · have same : Proof (Formula.eq (pair (.unary .pred (width k b)) (width k b)) x :: P :: T :: Δ)
          (.eq x (pair (.unary .pred (width k b)) (width k b))) := Proof.symmEq assumeEq
      exact cast (rightField same).symmEq (.conjIntro
        (replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinSelf _))
        (fitOfGap (widthEq _ _).symmEq))
    · exact .absurd (.impElim (nilFalse x) assumeEq)
  · have no : Proof (T.neg :: Δ) T.neg := .logical (.premise .zero)
    exact change (Orient.selectNo no (numeralEquation ys 0)) (Entries.nil _ _)

def birth (N p c i f e : Term n) (old : Proof Δ (state k b)) :
    Proof Δ (state k (afterBirth k N p b c (tag i f e))) :=
  change (marksAfter _ _ _ _ _ _ _ _) (append
    (extend old (fun hx => replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext hx)))
    (newMarks _ _ _ _ _ _ _ _))

end Marks

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
