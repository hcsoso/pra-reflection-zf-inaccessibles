import TimeTravelZF.MultiContinue

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Placement
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def summaryStep : Program 2 :=
  let i : Program 2 := .proj 0
  let fst := fun x : Program 2 => leftCode.apply₁ x
  let snd := fun x : Program 2 => rightCode.apply₁ x
  let mk := fun x y : Program 2 => pairCode.apply₂ x y
  let inc := fun x : Program 2 => add.apply₂ x (constNat 2 1)
  let tag := fst (pred.apply₁ i)
  let shape := fst tag
  let op := fst (snd tag)
  let args := snd (pred.apply₁ i)
  let l := fst args
  let a := readTable.apply₃ i (.proj 1) l
  let b := readTable.apply₃ i (.proj 1) (snd args)
  let joined := Lists.append.apply₂ (snd (snd a)) (snd (snd b))
  let bound := maximum (fst (snd a)) (fst (snd b))
  let g := gradeCode.apply₁ (snd (pred.apply₁ op))
  let binary := ifLt shape (constNat 2 3) (mk bound joined)
    (mk (maximum (inc g) bound) (nodeCode.apply₂ l joined))
  ifLt shape (constNat 2 1) (mk (constNat 2 0) (mk (constNat 2 1) (constNat 2 0)))
    (ifLt shape (constNat 2 2) (mk (inc (fst a)) (snd a))
      (mk (inc (maximum (fst a) (fst b))) binary))

def summary (x : Term n) := Term.unary Numeric.scan x
def summaryArgs (x : Term n) : Fin 2 → Term n :=
  Fin.cases x (Fin.cases (.unary (table summaryStep) x) Fin.elim0)

def summaryOpen (x : Term n) :
    Proof Δ (.eq (summary x) (.app summaryStep (summaryArgs x))) :=
  Unary.courseEq summaryStep x

structure Fields (Δ : List (Formula n)) (xs : Fin 2 → Term n) (s u g l r : Term n) where
  shape : Proof Δ (.eq (.app shapeP xs) s)
  op : Proof Δ (.eq (.app instructionP xs) u)
  child : Proof Δ (.eq (.app (leftCode.apply₁ (bodyP (.proj 0))) xs) l)
  left : Proof Δ (.eq (.app (readChild .leftCode) xs) (summary l))
  right : Proof Δ (.eq (.app (readChild .rightCode) xs) (summary r))

def summaryFields (s u g l r : Term n) :
    Fields Δ (summaryArgs (Stock.cellTerm s u g l r)) s u g l r := by
  let x := Stock.cellTerm s u g l r
  let xs := summaryArgs x
  let h := Term.binary .pairCode s (.binary .pairCode u g)
  have i : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have header := (firstEq i).eqTrans (headEq h (.binary .pairCode l r))
  have key := (unaryComp .rightCode _ xs header).eqTrans (pairFields.right _ _)
  have children := (moreEq i).eqTrans (tailEq h (.binary .pairCode l r))
  have a := (unaryComp .leftCode _ xs children).eqTrans (pairFields.left l r)
  have b := (unaryComp .rightCode _ xs children).eqTrans (pairFields.right l r)
  exact ⟨(unaryComp .leftCode _ xs header).eqTrans (pairFields.left _ _),
    (unaryComp .leftCode _ xs key).eqTrans (pairFields.left _ _),
    a,
    (ternaryComp .readTable _ (.proj 1) _ xs i (.equation (.proj 1 xs)) a).eqTrans
      (leftRead summaryStep h l r),
    (ternaryComp .readTable _ (.proj 1) _ xs i (.equation (.proj 1 xs)) b).eqTrans
      (rightRead summaryStep h l r)⟩


def entries (t : Term n) := Term.unary tableCode t

def entriesEq (t : Term n) : Proof Δ (.eq (entries t)
    (.unary .rightCode (.unary .rightCode (summary t)))) :=
  unaryComp .rightCode _ (Fin.cases t Fin.elim0)
    (unaryComp .rightCode _ _ (.refl _))

def second {ys : Fin 2 → Term n} (q : Program 2) {b : Program 2}
    (e : Proof Δ (.eq (.app b ys) x)) :
    Proof Δ (.eq (.unary .rightCode (.app (pairCode.apply₂ q b) ys)) x) :=
  (mapOne .rightCode (binaryComp .pairCode q b ys (.refl _) e)).eqTrans (pairFields.right _ _)

def childEntries {ys : Fin 2 → Term n} {q : Program 2}
    (e : Proof Δ (.eq (.app q ys) (summary x))) :
    Proof Δ (.eq (.app (rightCode.apply₁ (rightCode.apply₁ q)) ys) (entries x)) :=
  (unaryComp .rightCode _ ys (unaryComp .rightCode _ ys e)).eqTrans (entriesEq _).symmEq

end TreeScan.Travel.Placement

end TimeTravelZF.Aux.Replay.Numeric.Internal
