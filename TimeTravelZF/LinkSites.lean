import TimeTravelZF.LinkRun

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Sites
def check (q : Program 3) : Program 2 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let y := R (.proj 0)
  let id := L (R y)
  let entry := L (R (R y))
  (checkAt q).apply₂ (L (R (R (R id)))) (nodeCode.apply₂ (L y) (L (R entry)))

def valid (q : Program 3) (log : Term n) := Entries.allAt (check q) log .zero

def equation (q : Program 3) (k orig j v pc l w u ctx xs a kids : Term n) :
    Proof Δ (.eq (.binary (check q) (History.item k orig (site j v pc l w) u ctx xs a kids) .zero)
      (.binary (checkAt q) l (push orig ctx))) := by
  let row := History.item k orig (site j v pc l w) u ctx xs a kids
  let ys : Fin 2 → Term n := Fin.cases row (Fin.cases .zero Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have y := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have form := (unaryComp .leftCode _ ys y).eqTrans (pairFields.left _ _)
  have mid := (unaryComp .rightCode _ ys y).eqTrans (pairFields.right _ _)
  have label := (unaryComp .leftCode _ ys mid).eqTrans (pairFields.left _ _)
  have p1 := (unaryComp .rightCode _ ys label).eqTrans (pairFields.right _ _)
  have p2 := (unaryComp .rightCode _ ys p1).eqTrans (pairFields.right _ _)
  have p3 := (unaryComp .rightCode _ ys p2).eqTrans (pairFields.right _ _)
  have branch := (unaryComp .leftCode _ ys p3).eqTrans (pairFields.left _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  have env := (unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _)
  exact binaryComp (checkAt q) _ _ ys branch (binaryComp .nodeCode _ _ ys form env)

variable {q : Program 3}
def store (N s g pc w xs a refs : Term n) (old : Proof Δ (valid q log))
    (child : Proof Δ (provesAt q l (push f ctx))) :
    Proof Δ (valid q (add N s g f ctx pc w xs l a refs log)) :=
  Entries.append old ((equation q _ _ _ _ _ _ _ _ _ _ _ _).eqTrans child)

def fetch (old : Proof Δ (valid q log)) (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (provesAt q (Annotation.left t) (push (sourceF r) (context r))) :=
  (equation q (number r) (sourceF r) (origin t) (Annotation.pivot t) (counter t)
    (Annotation.left t) (Annotation.frame t) (Annotation.page t) (context r)
    (Annotation.deps t) (notes r) (children r)).symmEq.eqTrans
    (Entries.get old (.conjLeft (.conjRight hit)))
end Sites

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
