import TimeTravelZF.UnaryCourse

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script.Scan
open ArityProgram

/-- Expose the tag-two branch of the existing arity program. The
definitional equality below also checks the surrounding dispatch. -/
def arityStep : Program 2 :=
  let i : Program 2 := .proj 0
  let z := Program.zero 2
  let tag := tailP.apply₁ i
  let field := headP.apply₁ i
  let left := leftCode.apply₁ field
  let right := rightCode.apply₁ field
  let read := fun x : Program 2 => readTable.apply₃ i (.proj 1) x
  let atom := succ.apply₁ (succ.apply₁ (ifLt left right right left))
  let a := read left
  let b := read right
  let join := ifZero.apply₃ a z (ifZero.apply₃ b z (ifLt a b b a))
  let bind := ifLt (read field) (constNat 2 2) (read field) (pred.apply₁ (read field))
  let t := pred.apply₁ tag
  let u := pred.apply₁ t
  let v := pred.apply₁ u
  ifZero.apply₃ i z (ifZero.apply₃ tag atom (ifZero.apply₃ t atom
    (ifZero.apply₃ u (read field) (ifZero.apply₃ v join (ifZero.apply₃ (pred.apply₁ v) bind z)))))

theorem arityCode : setArity = course arityStep := rfl

def negCode (a : Term n) := Term.binary .nodeCode (.unary .succ .one) a

def chooseTwo {k : Nat} (xs : Fin k → Term n) {q : Program k} (a b c d : Program k)
    {y : Term n} (hq : Proof Δ (.eq (.app q xs) (.unary .succ .one)))
    (hc : Proof Δ (.eq (.app c xs) y)) :
    Proof Δ (.eq (.app (ifZero.apply₃ q a (ifZero.apply₃ (pred.apply₁ q) b
      (ifZero.apply₃ (pred.apply₁ (pred.apply₁ q)) c d))) xs) y) := by
  have e := (unaryComp .pred _ xs hq).eqTrans (predSucc _)
  have f := (unaryComp .pred _ xs e).eqTrans (predSucc .zero)
  exact takeSucc _ _ _ xs hq (takeSucc _ _ _ xs e (takeZero _ _ _ xs f hc))

def negArity (a : Term n) :
    Proof Δ (.eq (.unary setArity (negCode a)) (.unary setArity a)) := by
  let i := negCode a
  let tab := Term.unary (table arityStep) i
  let xs : Fin 2 → Term n := Fin.cases i (Fin.cases tab Fin.elim0)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have tag := (unaryComp tailP _ xs hi).eqTrans (pairFields.tailNode (.unary .succ .one) a)
  have body := (unaryComp headP _ xs hi).eqTrans (pairFields.headNode (.unary .succ .one) a)
  have sub := (ternaryComp .readTable _ (.proj 1) _ xs hi (.equation (.proj 1 xs)) body).eqTrans
    (Unary.readBody arityStep _ _)
  refine (Unary.courseEq arityStep i).eqTrans ?_
  unfold arityStep
  exact takeSucc (.proj 0) (.zero 2) _ xs (hi.eqTrans (nodeEq _ _))
    (chooseTwo xs _ _ _ _ tag sub)

def scopeValue (d x : Term n) :=
  Term.ternary .ifZero x .zero
    (.ternary .ifZero (.binary .sub (.unary .succ (.unary .succ d)) x) .zero .one)

def scopeOpen (d a x : Term n) (e : Proof Δ (.eq (.unary setArity a) x)) :
    Proof Δ (.eq (.binary scopedZF d a) (scopeValue d x)) := by
  let xs : Fin 2 → Term n := Fin.cases d (Fin.cases a Fin.elim0)
  have z : Proof Δ (.eq (.app (.zero 2) xs) .zero) := .equation (.zero xs)
  have v := (unaryComp setArity (.proj 1) xs (Δ := Δ) (.equation (.proj 1 xs))).eqTrans e
  have top := unaryComp .succ _ xs (unaryComp .succ (.proj 0) xs (Δ := Δ) (.equation (.proj 0 xs)))
  exact ternaryComp .ifZero _ _ _ xs v z
    (ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs top v) z (oneEq xs))

def negScope (d a : Term n) :
    Proof Δ (.eq (.binary scopedZF d (negCode a)) (.binary scopedZF d a)) :=
  (scopeOpen d _ _ (negArity a)).eqTrans (scopeOpen d a _ (.refl _)).symmEq

def denialScope (p a : Term n) (ok : Proof Δ (.eq (.binary checkZF p a) .one)) :
    Proof Δ (inScope .zero (denied a)) :=
  scopeCons (liveEq (negScope .zero a).symmEq (.conjLeft (proofEnd p a ok))) (nilScope _)

def checkedFormulaRow {g w : Program 2} {test : Program 3} (r : Local g w test) (p a : Term n)
    (ok : Proof Δ (.eq (.binary checkZF p a) .one)) :
    let s := firstState p (denied a)
    Proof Δ (.eq (.ternary test (frame p .zero (denied a))
      (hd (Certification.assembled g rules p s)) (hd (Certification.assembled w rules p s))) .one) :=
  formulaRow r p a ok (denialScope p a ok)

end Script.Scan

end TimeTravelZF.Aux.Replay.Numeric.Internal
