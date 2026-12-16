import TimeTravelZF.InstBound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Inst
open Script.Scan Rename

variable {a b x y h i d k r : Term n}

def guardP : Program 1 :=
  let cap := leftCode.apply₁ Lift.envP
  let v := add.apply₂ (sub.apply₂ cap Lift.remP) (rightCode.apply₁ Lift.envP)
  add.apply₂ (sub.apply₂ Lift.formulaP Lift.remP)
    (add.apply₂ (sub.apply₂ Lift.remP cap) (sub.apply₂ (succ.apply₁ v) Lift.depthP))

def guardTerm (a r k d : Term n) := Term.binary .add (.binary .sub a r)
  (.binary .add (.binary .sub r (.unary .leftCode k)) (.binary .sub (.unary .succ (limit k r)) d))

def guardEq {xs : Fin 1 → Term n} (f : Lift.Fields Δ xs a r k d) :
    Proof Δ (.eq (.app guardP xs) (guardTerm a r k d)) := by
  have c := unaryComp .leftCode _ xs f.data
  have v := binaryComp .add _ _ xs (binaryComp .sub _ _ xs c f.rem)
    (unaryComp .rightCode _ xs f.data)
  exact binaryComp .add _ _ xs (binaryComp .sub _ _ xs f.formula f.rem)
    (binaryComp .add _ _ xs (binaryComp .sub _ _ xs f.rem c)
      (binaryComp .sub _ _ xs (unaryComp .succ _ xs v) f.depth))

def testResult (a : Program 1) :=
  scopedZF.apply₂ Lift.depthP
    ((paramCourse (Renaming.step instantiateIndex)).apply₂ (pairCode.apply₂ a Lift.remP) Lift.envP)

def checkedBody (a r k d : Term n) :=
  Term.binary scopedZF d (Rename.entry instantiateIndex a r k)

def test : Program 1 :=
  let yes := constNat 1 1
  ifZero.apply₃ (guardP)
    (ifZero.apply₃ (scopedZF.apply₂ (succ.apply₁ Lift.depthP) Lift.formulaP) yes
      (ifZero.apply₃ (testResult Lift.formulaP) (.zero 1) yes)) yes

def next : Program 1 :=
  let tag := tailP.apply₁ Lift.formulaP
  let l := leftCode.apply₁ Lift.bodyP
  let r := rightCode.apply₁ Lift.bodyP
  let again := fun x => Lift.packP x Lift.remP Lift.envP Lift.depthP
  ifLt tag (constNat 1 3) (again Lift.bodyP)
    (ifLt tag (constNat 1 4) (ifZero.apply₃ (testResult l) (again l) (again r))
      (Lift.packP Lift.bodyP (pred.apply₁ Lift.remP) Lift.envP (succ.apply₁ Lift.depthP)))

def descent : Descent := ⟨test,.leftCode,next⟩
def bodyEq {xs : Fin 1 → Term n} {a r k d x : Term n} {p : Program 1}
    (h : Lift.Fields Δ xs a r k d) (e : Proof Δ (.eq (.app p xs) x)) :
    Proof Δ (.eq (.app (testResult p) xs) (checkedBody x r k d)) :=
  binaryComp scopedZF _ _ xs h.depth
    (binaryComp (paramCourse (Renaming.step instantiateIndex)) _ _ xs
      (binaryComp .pairCode _ _ xs e h.rem) h.data)

def value (a r k d : Term n) :=
  Term.ternary .ifZero (guardTerm a r k d)
    (.ternary .ifZero (.binary scopedZF (.unary .succ d) a) .one
      (.ternary .ifZero (checkedBody a r k d) .zero .one)) .one

def openTest (a r k d : Term n) :
    Proof Δ (.eq (.unary test (Lift.request a r k d)) (value a r k d)) := by
  let xs := Lift.args a r k d
  have h := Lift.fields (Δ := Δ) a r k d
  have yes := oneEq (Δ := Δ) xs
  exact ternaryComp .ifZero _ _ _ xs (guardEq h)
    (ternaryComp .ifZero _ _ _ xs (binaryComp scopedZF _ _ xs (unaryComp .succ _ xs h.depth) h.formula) yes
      (ternaryComp .ifZero _ (.zero 1) _ xs (bodyEq h h.formula) (.equation (.zero xs)) yes)) yes
end TreeScan.Inst
end TimeTravelZF.Aux.Replay.Numeric.Internal
