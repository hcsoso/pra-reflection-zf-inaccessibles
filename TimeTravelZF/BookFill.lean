import TimeTravelZF.BookFold

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
def keepValue : Program 2 := fixed 0 (.proj 0)
def replaceIndex : Program 2 :=
  ifOne (equalP (.proj 0) (leftCode.apply₁ (.proj 1)))
    (fixed 0 (rightCode.apply₁ (.proj 1))) (fixed 1 (.proj 0))
def fillCode := paramCourse (step keepValue replaceIndex)
def request (i : Nat) (a : Term n) := Term.binary .pairCode (.numeral i) a
def fill (d : Nat) (v : Term n) : E n → E n
  | .lit a => .lit a
  | .bound i => if i = d then .lit v else .bound i
  | .next t => inc (fill d v t)
  | .bin m t u => combine m (fill d v t) (fill d v u)

def leaves (i d : Nat) (v : Term n) :
    Proof Δ (.eq (.binary replaceIndex (.numeral i) (request d v)) (encode (fill d v (.bound i)))) := by
  let ys : Fin 2 → Term n := Fin.cases (.numeral i) (Fin.cases (request d v) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) (.numeral i)) := .equation (.proj 0 ys)
  have f : Proof Δ (.eq (.app (.proj 1) ys) (request d v)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys f).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys f).eqTrans (pairFields.right _ _)
  rw [fill]
  split
  · subst i
    exact Orient.selectYes (Orient.equalYes e l) (fixedEq 0 r)
  · rename_i ne
    exact Orient.selectNo (Orient.equalNo e l (Travel.Anchor.distinct _ _ ne)) (fixedEq 1 e)

def fillEq (d : Nat) (v : Term n) (t : E n) :
    Proof Δ (.eq (.binary fillCode (encode t) (request d v)) (encode (fill d v t))) := by
  match t with
  | .lit a =>
    let ys : Fin 2 → Term n := Fin.cases a (Fin.cases (request d v) Fin.elim0)
    exact (lowEq keepValue replaceIndex a _).eqTrans (fixedEq 0 (.equation (.proj 0 ys)))
  | .bound i => exact (highEq keepValue replaceIndex (.numeral i) _).eqTrans (leaves i d v)
  | .next t => exact succEq keepValue replaceIndex (fillEq d v t)
  | .bin m t u => exact binEq keepValue replaceIndex m (fillEq d v t) (fillEq d v u)
termination_by structural t
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
