import TimeTravelZF.BoundaryGrowth
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

namespace Target
open Script.Scan TreeScan TreeScan.Travel.Inputs.Archive
variable {d r x y j : Term n}

open Travel.Grid

def finishBoard (N p d g m k c f e : Term n) :=
  let s := pair p (body d g m k)
  let u := label c f e
  Term.ternary (Machine.closeBoard 0) (.ternary (Machine.enlargeCode 0) N s u)
    (.unary .leftCode (.ternary Machine.graph N s u)) (.ternary Machine.extras N s u)

def graphStep (d g e : Term n) :=
  sat (.unary .succ (.unary Lists.size d)) (.unary .leftCode g)
    (Travel.cat (.unary .rightCode g) e)

def finishEq (N p d g m k c f e z : Term n) (ok : Proof Δ (flat d)) (cond : Marked c f z d Δ) :
    Proof Δ (.eq (finishBoard N p d g m k c f e)
      (body (savedPage d (stamp N p d f)) (graphStep d g e) (Travel.cat m z) k)) := by
  let xs : Fin 3 → Term n := Fin.cases N
    (Fin.cases (pair p (body d g m k)) (Fin.cases (label c f e) Fin.elim0))
  have st : Proof Δ (.eq (.app (.proj 1) xs) (pair p (body d g m k))) := .equation (.proj 1 xs)
  have spec : Proof Δ (.eq (.app Machine.arg xs) (label c f e)) := .equation (.proj 2 xs)
  have graph := left (right (right st))
  have extra := binaryComp Lists.append _ _ xs (unaryComp .rightCode _ xs graph)
    (right (right (right spec)))
  have out := mapThree (Machine.closeBoard 0) (grow N p d g m k c f e z ok cond)
    (mapOne .leftCode graph) extra
  have valid : Proof Δ (flat (savedPage d (stamp N p d f))) := flatAdd ok _
  exact (out.eqTrans (closeBoard valid _ _ _ _)).eqTrans
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapThree Diagram.saturate (appendSize _ _) (.refl _) (.refl _)) (.refl _)))

def oldRoofGraph (s : Term n) :=
  let g := Travel.Birth.diagram s
  graphStep (Travel.dots s) g (.ternary Diagram.birthEdges (Travel.dots s) (.unary .rightCode g) .zero)

def roofGraph (N p d m k c z s : Term n) (ok : Proof Δ (flat d)) (cond : Marked c .one z d Δ)
    (len : Proof Δ (.eq (.unary Lists.size d) (Travel.Birth.count s))) :
    let g := Travel.Birth.diagram s
    Proof Δ (.eq (closedRoof N p (body d g m k) c)
      (body (savedPage d (stamp N p d .one)) (Travel.Birth.update s .zero) (Travel.cat m z) k)) := by
  let g := Travel.Birth.diagram s
  let e := Term.binary (Machine.upperEdges 0) (body d g m k) .zero
  have h := finishEq N p d g m k c .one e z ok cond
  have arrows := upperMatch ok (pair g (pair m k)) (.unary .rightCode g) len
  have eq : Proof Δ (.eq (graphStep d g e) (oldRoofGraph s)) :=
    mapThree Diagram.saturate (mapOne .succ len) (.refl _) (mapTwo Lists.append (.refl _) arrows)
  exact h.eqTrans (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (eq.eqTrans (Travel.Birth.updateEq s .zero).symmEq) (.refl _)))

def roofGraphAt (N p d g m k c z : Term n) (ok : Proof Δ (flat d)) (cond : Marked c .one z d Δ) :
    let e := Term.ternary Diagram.birthEdges d (.unary .rightCode g) .zero
    Proof Δ (.eq (closedRoof N p (body d g m k) c)
      (body (savedPage d (stamp N p d .one)) (graphStep d g e) (Travel.cat m z) k)) := by
  let e := Term.binary (Machine.upperEdges 0) (body d g m k) .zero
  have h := finishEq N p d g m k c .one e z ok cond
  have arrows := upperMatch ok (pair g (pair m k)) (.unary .rightCode g) (.refl _)
  exact h.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode
    (mapThree Diagram.saturate (.refl _) (.refl _) (mapTwo Lists.append (.refl _) arrows)) (.refl _)))
end Target

end TimeTravelZF.Inaccessible.Deduction
