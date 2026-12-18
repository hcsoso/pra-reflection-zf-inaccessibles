import TimeTravelZF.BoundaryMergeBridge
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

def params (k : Nat) (u a v : Term n) :=
  Term.binary Lists.zipEdges (Return.history v) (.binary (Machine.Trip.slots k) (Return.history a) (count u))

def lowerLinks (k : Nat) (u d j : Term n) :=
  mapped (Machine.Trip.edge k false) (chosen Machine.Trip.lowerTest
    (.binary Lists.zipEdges (indices (width k u)) (Return.history d)) (pair (down u) j)) (count u)

def links (k : Nat) (u b a d v j z : Term n) :
    Proof Δ (.eq (glued k u b (fields a d v j z))
      (cat (cat (.ternary (Machine.Trip.relations k Machine.Trip.same) u b (fields a d v j z))
        (params k u a v)) (lowerLinks k u d j))) := by
  let ys := input u b (fields a d v j z)
  have arg : Proof Δ (.eq (.app Machine.arg ys) (fields a d v j z)) := .equation (.proj 2 ys)
  have left : Proof Δ (.eq (.app (.proj 0) ys) u) := .equation (.proj 0 ys)
  have off : Proof Δ (.eq (.app Machine.Trip.offset ys) (count u)) := offsetEq _ _ _
  have aH := unaryComp Machine.Trip.history _ ys (Target.left arg)
  have vH := unaryComp Machine.Trip.history _ ys (Target.left (Target.right (Target.right arg)))
  have dH := unaryComp Machine.Trip.history _ ys (Target.left (Target.right arg))
  have zipped := binaryComp Lists.zipEdges _ _ ys vH (binaryComp (Machine.Trip.slots k) _ _ ys aH off)
  have es := binaryComp Lists.zipEdges _ _ ys
    (unaryComp Lists.indices _ ys (unaryComp (Machine.width k) _ ys left)) dH
  let us : Fin 1 → Term n := Fin.cases u Fin.elim0
  have eq : Proof Δ (.eq (.unary Machine.Trip.down u) (down u)) :=
    unaryComp .rightCode _ us (unaryComp .leftCode .rightCode us (.refl _))
  have test := binaryComp .pairCode _ _ ys ((unaryComp Machine.Trip.down _ ys left).eqTrans eq)
    (Target.left (Target.right (Target.right (Target.right arg))))
  have sel := binaryComp (Lists.selectBy Machine.Trip.lowerTest) _ _ ys es test
  exact binaryComp Lists.append _ _ ys (binaryComp Lists.append
    (Machine.Trip.relations k Machine.Trip.same) _ ys (.refl _) zipped)
      (binaryComp (Machine.Trip.shifted k false) _ _ ys sel off)

def edgeEq (k : Nat) (u x y : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.edge k false) (pair x y) (count u))
      (pair x (image k u y))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair x y) (Fin.cases (count u) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (pair x y)) := .equation (.proj 0 ys)
  exact binaryComp .pairCode _ _ ys (Target.left e)
    (binaryComp (Machine.Trip.shift k) _ (.proj 1) ys (Target.right e) (.equation (.proj 1 ys)))

def lowerHit (hx : Proof Δ (Internal.lower (width k u) (.unary .succ x)))
    (live : Proof Δ (slot (Return.history d) x y)) (lt : Proof Δ (mem (down u) (pair x j))) :
    Proof Δ (mem (lowerLinks k u d j) (pair x (image k u y))) := by
  have hit := selected (Travel.Agreement.lowerPass y lt)
    (Travel.Agreement.zipHit (Travel.Agreement.rangeSlot hx) live)
  let op := Machine.Trip.edge k false
  exact (mapTwo Lists.member (.refl _) (edgeEq k u x y).symmEq).eqTrans
    (.impElim ((Travel.Anchor.mapLaw op).prove (Travel.Anchor.mapRules _) _ _ _) hit)

def parameterHit (k : Nat) (u : Term n) (l : Proof Δ (slot (Return.history v) i x))
    (r : Proof Δ (slot (Return.history a) i y)) :
    Proof Δ (mem (params k u a v) (pair x (image k u y))) :=
  Travel.Agreement.zipHit l (mappedSlot (Machine.Trip.shift k) (count u) r)

end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
