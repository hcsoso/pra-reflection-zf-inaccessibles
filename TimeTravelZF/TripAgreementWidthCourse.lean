import TimeTravelZF.TripAgreementWidthAddress

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

def address (X D : Program 2) := pairCode.apply₂ X (add.apply₂ X (add.apply₂ X D))
def sourceP : Program 2 := leftCode.apply₁ (.proj 0)
def widthP : Program 2 := Program.sub.apply₂ (Program.sub.apply₂ (rightCode.apply₁ (.proj 0)) sourceP) sourceP
def readP (X D : Program 2) := readTable.apply₃ (.proj 0) (.proj 1) (address X D)

/-- A local rule can consult the left subtree at the current width or
under a fresh object, and the right subtree at the current width. -/
def step (rule : Program 5) : Program 2 :=
  let kids := headP.apply₁ sourceP
  let L := leftCode.apply₁ kids
  let R := rightCode.apply₁ kids
  .comp rule (.cons sourceP (.cons widthP (.cons (readP L widthP)
    (.cons (readP L (succ.apply₁ widthP)) (.cons (readP R widthP) .nil)))))

def run (rule : Program 5) (x d : Term n) := Term.unary (course (step rule)) (key x d)
def args (rule : Program 5) (x d l r : Term n) : Fin 5 → Term n :=
  Fin.cases x (Fin.cases d (Fin.cases (run rule l d)
    (Fin.cases (run rule l (.unary .succ d)) (Fin.cases (run rule r d) Fin.elim0))))

def readChild {ys : Fin 2 → Term n} {X D : Program 2} (rule : Program 5)
    (idx : Proof Δ (.eq (.app (.proj 0) ys) i))
    (tab : Proof Δ (.eq (.app (.proj 1) ys) (.unary (table (step rule)) i)))
    (child : Proof Δ (.eq (.app X ys) x)) (width : Proof Δ (.eq (.app D ys) d))
    (lt : Proof Δ (Internal.lower i (.unary .succ (key x d)))) :
    Proof Δ (.eq (.app (readP X D) ys) (run rule x d)) := by
  have k := binaryComp .pairCode _ _ ys child (binaryComp .add _ _ ys child
    (binaryComp .add _ _ ys child width))
  exact (ternaryComp .readTable _ _ _ ys idx tab k).eqTrans
    (readBelow _ (lt.symmEq.eqTrans (addComm _ _)))

def unfoldNode (rule : Program 5) (h l r d : Term n) :
    let x := node h l r
    Proof Δ (.eq (run rule x d) (.app rule (args rule x d l r))) := by
  let x := node h l r
  let i := key x d
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (.unary (table (step rule)) i) Fin.elim0)
  have idx : Proof Δ (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have tab : Proof Δ (.eq (.app (.proj 1) ys) (.unary (table (step rule)) i)) := .equation (.proj 1 ys)
  have base := (unaryComp .leftCode _ ys idx).eqTrans (pairFields.left x (reserve x d))
  have width := (binaryComp .sub _ _ ys (binaryComp .sub _ _ ys
    (unaryComp .rightCode _ ys idx) (unaryComp .leftCode _ ys idx))
    (unaryComp .leftCode _ ys idx)).eqTrans (extract x d)
  have kids := (unaryComp headP _ ys base).eqTrans (pairFields.headNode h (pair l r))
  have left := (unaryComp .leftCode _ ys kids).eqTrans (pairFields.left l r)
  have right := (unaryComp .rightCode _ ys kids).eqTrans (pairFields.right l r)
  have L := leftSmaller (Δ := Δ) h l r
  have R := rightSmaller (Δ := Δ) h l r
  refine (Unary.courseEq (step rule) i).eqTrans ?_
  unfold step
  refine Proof.replaceArgs (f := rule) (ys := args rule x d l r) (.equation (.comp _ _ ys)) ?_
  exact Inputs.Annotation.consEq base (Inputs.Annotation.consEq width
    (Inputs.Annotation.consEq (readChild rule idx tab left width (less d L))
    (Inputs.Annotation.consEq (readChild rule idx tab left (unaryComp .succ _ ys width) (deeper d L))
    (Inputs.Annotation.consEq (readChild rule idx tab right width (less d R)) (fun j => Fin.elim0 j)))))
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
