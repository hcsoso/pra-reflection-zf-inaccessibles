import TimeTravelZF.TripAgreementWidthTrim

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler.Replacement
open Lowering ZF.Bisimulation
open Source.Family (pairP uniqueP functionalP outputP hitP boundP filterP)
open Compiler.Selection (Fit OK conj imp neg bind quote flipAt weakenAt branchAt)
open Replace
local notation "C" => Source.Matrix.cons
variable {U V P Q G : Program 2} {xs : Fin 2 → Term n}

open Source.Family (firstCode secondCode secondShift thirdCode)
open Source.Schema (single)

def chooseWidth (v g h : Program 2) (fit : Fit Δ xs (.unary .succ d) U)
    (yes : OK Δ xs (.unary .succ d) P) (no : OK Δ xs d Q) :
    OK Δ xs d (Replace.choose U v g h P Q) :=
  Emit.cutAt g (bind fit) (Emit.witnessAt U (C (fixed 10 U) g)
    (weakenAt (C U (C v h)) yes)) no

def initialLevel (d : Term n) (sc : Proof Δ (fitsAt (Ax.limit 8 k) a)) :
    Level Δ a (.unary .succ (.unary .succ k))
      (.unary .succ (.unary .succ (plus d k))) 0 := by
  have bound : Proof Δ (Internal.lower (plus d k) k) := fitOfGap (addComm k d)
  exact ⟨liveEq (mapTwo scopedZF (Raise.addBump k 2) (.refl _)) sc,
    replaceBound (.refl _) (addZero _).symmEq (incBound (incBound bound)),
    incBound (incBound (fitOfGap (zeroAdd _)))⟩

def filterChild (d : Term n) (sc : Proof Δ (fitsAt (Ax.limit 8 k) a)) :
    OK Δ (Replace.inputs a k) (.unary .succ (.unary .succ (plus d k)))
      (Source.Family.filterWith Source.Family.separationBase) := by
  let xs := Replace.inputs a k
  have e : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 _)
  have r : Proof Δ (.eq (.app (.proj 1) xs) k) := .equation (.proj 1 _)
  have proof := Match.Width.Clause.separation d (.unary .succ k) (condition a) (conditionScope sc)
  have eq := binaryComp Source.Family.separationBase _ _ xs (criterionEq e) (unaryComp .succ _ xs r)
  exact moveRaw eq.symmEq (mapOne .succ (addSucc d k)) proof

def filterWidth (h : Level Δ a k d 0)
    (child : OK Δ (Replace.inputs a b) (.unary .succ d) P)
    (sep : OK Δ (Replace.inputs a b) d (Source.Family.filterWith Source.Family.separationBase)) :
    OK Δ (Replace.inputs a b) d (filterProgram P) := by
  have z := sidesAt (b := b) h.next.next
  have filter : Fit Δ (Replace.inputs a b) (.unary .succ d) filterP.p :=
    allAt (iffAt z.left (conj z.mem z.output))
  have image : Fit Δ (Replace.inputs a b) (.unary .succ d) (Source.Family.imageP 1 2).p :=
    allAt (iffAt z.left z.output)
  exact chooseWidth Source.Family.filterLift.p secondCode.p secondShift.p filter
    (openAt (G := filtered) 0 (Source.Family.imageP 2 3).p (h.next.live 0) image
      (weakenAt Replace.childCtx child))
    (weakenAt (C filterP.ex.neg.p secondCode.p) sep)

def boundWidth (h : Level Δ a k d 0) : Fit Δ (Replace.inputs a b) d (boundP 0 1 1).p := by
  have f : Fit Δ (Replace.inputs a b) (.unary .succ d) (Source.Family.skipP 1 0 3).ex.p :=
    bind (h.next.next.pair 1 0)
  have hit : Fit Δ (Replace.inputs a b) (.unary .succ d) (hitP 1 0 2).p :=
    bind (conj (h.next.next.fixed (.mem 0 2)) (h.next.next.pair 1 0))
  exact neg (bind (conj (h.next.fixed (.mem 0 2)) (conj f (neg hit))))

def collectWidth (h : Level Δ a k (.unary .succ d) 0) (child : OK Δ (Replace.inputs a b) (.unary .succ d) P) :
    OK Δ (Replace.inputs a b) d (collectProgram P) := by
  let xs := Replace.inputs a b
  have e : Proof Δ (.eq (.app (.proj 0) xs) a) := .equation (.proj 0 _)
  have eq := binaryComp .pairCode _ _ xs (numeralEquation xs 0)
    (Transfer.translatedSlots (Source.Schema.relationP 0 1 3) h.scope e)
  have width := replaceBound (.refl _) (addZero k) h.room
  have fit := ImageScope.preserve (widen (Replace.skipScope h.scope) (incBound width))
  exact chooseWidth (boundP 0 2 2).ex.p firstCode.p firstUp (boundWidth h)
    (weakenAt secondCode.p child)
    (Emit.scopedEnd (j := 19) (C (boundP 0 1 1).ex.neg.p firstCode.p) eq
      (WidthScan.collectLeaf _ (Inst.strip h.slots) fit))

end Compiler.Replacement
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
