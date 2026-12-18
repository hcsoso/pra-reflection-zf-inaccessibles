import TimeTravelZF.BoundaryCollectionBatch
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
def count (u : Term n) := size (fst u)
def image (k : Nat) (u j : Term n) := Term.binary (Machine.Trip.shift k) j (count u)
def joinP (k : Nat) := Machine.Trip.join (Machine.Trip.pasteDots k)
  (Machine.Trip.relations k Machine.Trip.readMarks)
def joined (k : Nat) (u b q : Term n) := Term.ternary (joinP k) u b q
def glued (k : Nat) (u b q : Term n) := Term.ternary (Machine.Trip.glueCode k) u b q
def arrowsAt (k : Nat) (u b q : Term n) := Term.ternary (Machine.Trip.arrowsCode k) u b q
def diagram (k : Nat) (u b q : Term n) :=
  closedGraph k (joined k u b q) (glued k u b q) (arrowsAt k u b q)
def output (k : Nat) (u b q : Term n) := Term.ternary (Machine.Trip.pasteCode k) u b q

def countEq (u : Term n) :
    Proof Δ (.eq (.unary Machine.Trip.count u) (count u)) := by
  let ys : Fin 1 → Term n := Fin.cases u Fin.elim0
  exact unaryComp Lists.size .leftCode ys (.refl _)

def offsetEq (u b q : Term n) :
    Proof Δ (.eq (.ternary Machine.Trip.offset u b q) (count u)) := by
  let ys := input u b q
  exact (unaryComp Machine.Trip.count (.proj 0) ys (.equation (.proj 0 ys))).eqTrans (countEq _)

def limits (u q : Term n) := pair (count u) (.unary .pred (Return.credit (fst q)))
def combined (k : Nat) (u b q : Term n) := cat (fst u)
  (.binary (Machine.Trip.copies k) (fst b) (limits u q))

def dotsEq (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (.ternary (Machine.Trip.pasteDots k) u b q) (combined k u b q)) := by
  let ys := input u b q
  have a := unaryComp (Δ := Δ) .leftCode (.proj 2) ys (.equation (.proj 2 ys))
  have credit := unaryComp Machine.Trip.credit _ ys a
  have bounds := binaryComp .pairCode Machine.Trip.offset _ ys (offsetEq _ _ _) (unaryComp .pred _ ys credit)
  have ds := unaryComp (Δ := Δ) .leftCode (.proj 1) ys (.equation (.proj 1 ys))
  exact binaryComp Lists.append _ _ ys (unaryComp .leftCode (.proj 0) ys (.equation (.proj 0 ys)))
    (binaryComp (Machine.Trip.copies k) _ _ ys ds bounds)

def joinEq (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (joined k u b q) (Target.body (combined k u b q) (fst (snd u))
      (.ternary (Machine.Trip.relations k Machine.Trip.readMarks) u b q) (controls u))) := by
  let ys := input u b q
  have prior := unaryComp (Δ := Δ) .rightCode (.proj 0) ys (.equation (.proj 0 ys))
  have ctl := unaryComp .rightCode _ ys (unaryComp .rightCode _ ys prior)
  exact binaryComp .pairCode (Machine.Trip.pasteDots k) _ ys (dotsEq k u b q)
    (binaryComp .pairCode _ _ ys (unaryComp .leftCode _ ys prior)
      (binaryComp .pairCode (Machine.Trip.relations k Machine.Trip.readMarks) _ ys (.refl _) ctl))

def outputEq (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (output k u b q) (Target.body (combined k u b q) (diagram k u b q)
      (.ternary (Machine.Trip.relations k Machine.Trip.readMarks) u b q) (controls u))) := by
  let ys := input u b q
  let zs := input (joined k u b q) (glued k u b q) (arrowsAt k u b q)
  have cl := ternaryComp (Δ := Δ) (Machine.closeBoard k) (joinP k)
    (Machine.Trip.glueCode k) (Machine.Trip.arrowsCode k) ys (.refl _) (.refl _) (.refl _)
  exact cl.eqTrans ((binaryComp Machine.replaceGraph (.proj 0) (Machine.closeGraph k) zs
    ((Proof.equation (.proj 0 zs)).eqTrans (joinEq k u b q)) (.refl _)).eqTrans
      (Target.replace _ _ _ _))

def diagramEq (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (fst (snd (output k u b q))) (diagram k u b q)) :=
  (mapOne .leftCode ((mapOne .rightCode (outputEq _ _ _ _)).eqTrans
    (pairFields.right _ _))).eqTrans (pairFields.left _ _)

def total (k : Nat) (u b q : Term n) :
    Proof Δ (.eq (width k (joined k u b q)) (plus (width k u) (count b))) := by
  have ds := (mapOne .leftCode (joinEq (Δ := Δ) k u b q)).eqTrans (pairFields.left _ _)
  have len := Proof.conjLeft ((Travel.Anchor.sizeLaw (Machine.Trip.carry k)).prove (Δ := Δ)
    (Travel.Anchor.sizeRules _) (fst u) (.binary (Machine.Trip.copies k) (fst b) (limits u q)) .zero)
  have sum := (mapOne Lists.size ds).eqTrans (len.eqTrans
    (mapTwo .add (.refl _) (View.mappedSize (Machine.Trip.carry k) (fst b) (limits u q))))
  exact (widthEq _ _).eqTrans ((mapTwo .add (.refl _) sum).eqTrans
    ((addAssoc _ _ _).symmEq.eqTrans (mapTwo .add (widthEq _ _).symmEq (.refl _))))

def leftBound (b q : Term n) (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x))) :
    Proof Δ (Internal.lower (width k (joined k u b q)) (.unary .succ x)) :=
  extendBound (fitOfGap (total k u b q).symmEq) hx

def rightBound (u q : Term n) (hx : Proof Δ (Internal.lower (width k b) (.unary .succ x))) :
    Proof Δ (Internal.lower (width k (joined k u b q)) (.unary .succ (image k u x))) := by
  refine casesOf (P := Internal.lower x (.numeral k)) (Q := upper x (.numeral k))
    (Internal.compare x (.numeral k)) ?_ ?_
  · have le : Proof (Internal.lower x (.numeral k) :: Δ) (Internal.lower x (.numeral k)) := assumeEq
    have sum := (total (Δ := Internal.lower x (.numeral k) :: Δ) k u b q).eqTrans
      ((mapTwo .add (widthEq _ _) (.refl _)).eqTrans
        ((mapTwo .add (addComm _ _) (.refl _)).eqTrans ((addAssoc _ _ _).eqTrans
          (mapTwo .add (.refl _) (widthEq k b).symmEq))))
    exact replaceBound sum.symmEq (mapOne .succ (shifted (count u) le).symmEq)
      (Grid.offset (count u) (PRA.under _ hx))
  · have lt : Proof (upper x (.numeral k) :: Δ) (slotBound k x) := PairRange.strictBound assumeEq
    exact replaceBound (.refl _) (mapOne .succ (pinned (count u) lt).symmEq)
      (leftBound b q (within u lt))
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
