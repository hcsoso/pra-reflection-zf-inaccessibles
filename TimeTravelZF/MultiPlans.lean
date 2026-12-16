import TimeTravelZF.MultiPrepare

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {ys : Fin 3 → Term n} {q : Nat} {op : Program 3}

structure Info (Δ : List (Formula n)) (ys : Fin 3 → Term n) (x m d ctx w xs : Term n) where
  base : Proof Δ (.eq (.app Plans.base ys) x)
  width : Proof Δ (.eq (.app Plans.widthP ys) m)
  body : Proof Δ (.eq (.app Plans.payload ys) d)
  context : Proof Δ (.eq (.app (rightCode.apply₁ (.proj 1)) ys) ctx)
  frame : Proof Δ (.eq (.app (leftCode.apply₁ (.proj 2)) ys) w)
  slots : Proof Δ (.eq (.app (rightCode.apply₁ (.proj 2)) ys) xs)

def info (s g : Term n) (q : Nat) (d ctx w xs : Term n) :
    Info Δ (args s g q d ctx w xs) (index s g) (Birth.count s) d ctx w xs := by
  let ys := args s g q d ctx w xs
  have a : Proof Δ (.eq (.app (.proj 0) ys) (data s g)) := .equation (.proj 0 ys)
  have b : Proof Δ (.eq (.app (.proj 1) ys) (metaData q d ctx)) := .equation (.proj 1 ys)
  have c : Proof Δ (.eq (.app (.proj 2) ys) (pair w xs)) := .equation (.proj 2 ys)
  exact ⟨firstField a,secondField a,(moreEq (firstField b)).eqTrans (tailEq _ _),
    secondField b,firstField c,secondField c⟩

def Info.read (h : Info Δ ys x m d ctx w xs) (e : Proof Δ (.eq (.app op ys) f))
    (sel : Proof Δ (Exit.selected ctx xs f b)) :
    Proof Δ (.eq (.app (Plans.get op) ys) b) :=
  (ternaryComp readSlot _ _ _ ys h.context h.slots e).eqTrans (getEq sel)

def Info.answer {actions value : Program 3}
    (h : Info Δ ys x m d ctx w xs) (e : Proof Δ (.eq (.app op ys) f))
    (sel : Proof Δ (Exit.selected ctx xs (neg f) (denial y r frame deps)))
    (b : Proof Δ (.eq (.app actions ys) batch)) (a : Proof Δ (.eq (.app value ys) arg)) :
    Proof Δ (.eq (.app (Plans.answer actions op value) ys) (request batch y r frame deps arg)) :=
  binaryComp .pairCode _ _ ys b (binaryComp .pairCode _ _ ys (h.read (fixedEq 8 e) sel) a)

def bankTape (x m : Term n) :=
  push (Birth.action (plus m (.numeral 4)) .one) (Birth.tape x (.numeral 3))

def bankArg (m : Term n) :=
  let i := plus m (.numeral 6)
  let row := push (plus m (.numeral 3)) (push (plus m (.numeral 4)) (push i .zero))
  tagTerm 3 (pair i (tagTerm 1 row))

def bankPlan (h : Info Δ ys x m d ctx w xs)
    (sel : Proof Δ (Exit.selected ctx xs (neg Fresh.banks) (denial y r frame deps))) :
    Proof Δ (.eq (.app Plans.bankPlan ys) (request (bankTape x m) y r frame deps (bankArg m))) := by
  have z := numeralEquation (Δ := Δ) ys 0
  have a := binaryComp .add _ _ ys h.width (numeralEquation ys 3)
  have b := binaryComp .add _ _ ys h.width (numeralEquation ys 4)
  have i := binaryComp .add _ _ ys h.width (numeralEquation ys 6)
  have t := fixedEq 0 (binaryComp .pairCode _ _ ys h.base (numeralEquation ys 3))
  have u := fixedEq 0 (binaryComp .pairCode _ _ ys b (oneEq ys))
  have tape := binaryComp .nodeCode _ _ ys u (binaryComp .nodeCode _ _ ys t z)
  have row := binaryComp .nodeCode _ _ ys a
    (binaryComp .nodeCode _ _ ys b (binaryComp .nodeCode _ _ ys i z))
  exact h.answer (fixedEq 10 (fixedEq 4 z)) sel tape
    (fixedEq 3 (binaryComp .pairCode _ _ ys i (fixedEq 1 row)))

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
