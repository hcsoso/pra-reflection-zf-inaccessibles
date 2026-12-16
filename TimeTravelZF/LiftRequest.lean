import TimeTravelZF.AtomicScope

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Lift
open Script.Scan Rename

def request (a r k d : Term n) := Rename.key a (Rename.key r (Rename.key k d))
def packP (a r k d : Program 1) := pairCode.apply₂ a (pairCode.apply₂ r (pairCode.apply₂ k d))
def rest := rightCode.apply₁ rightCode
def remP := leftCode.apply₁ rightCode
def envP := leftCode.apply₁ rest
def depthP := rightCode.apply₁ rest
def formulaP : Program 1 := .leftCode
def bodyP := headP.apply₁ formulaP
/-- A numerical renaming with a certified bound on the new context
width. Extending the context under a binder commutes with this bound. -/
structure Shift where
  indexMap : Program 2
  width : Program 1
  succWidth : ∀ {n : Nat} {Γ : List (Formula n)} (d : Term n),
    Proof Γ (.eq (.unary width (.unary .succ d)) (.unary .succ (.unary width d)))
  atom : ∀ {n : Nat} {Γ : List (Formula n)} (j : Nat), j < 2 → ∀ x y r k d : Term n,
    Proof Γ (fitsAt d (joinCode j x y)) →
    Proof Γ (fitsAt (.unary width d) (Rename.entry indexMap (joinCode j x y) r k))

def ordinary : Shift where
  indexMap := liftIndex
  width := .succ
  succWidth _ := .refl _
  atom := liftAtomScope

variable (s : Shift)

def testResult (a : Program 1) :=
  scopedZF.apply₂ (s.width.apply₁ depthP)
    ((paramCourse (Renaming.step s.indexMap)).apply₂ (pairCode.apply₂ a remP) envP)

def result (a r k d : Term n) :=
  Term.binary scopedZF (.unary s.width d) (Rename.entry s.indexMap a r k)

def test : Program 1 :=
  let yes := constNat 1 1
  ifZero.apply₃ (sub.apply₂ formulaP remP)
    (ifZero.apply₃ (scopedZF.apply₂ depthP formulaP) yes
      (ifZero.apply₃ (testResult s formulaP) (.zero 1) yes)) yes

def next : Program 1 :=
  let tag := tailP.apply₁ formulaP
  let l := leftCode.apply₁ bodyP
  let r := rightCode.apply₁ bodyP
  let again := fun x => packP x remP envP depthP
  ifLt tag (constNat 1 3) (again bodyP)
    (ifLt tag (constNat 1 4) (ifZero.apply₃ (testResult s l) (again l) (again r))
      (packP bodyP (pred.apply₁ remP) envP (succ.apply₁ depthP)))

def descent : Descent := ⟨test s,.leftCode,next s⟩
def args (a r k d : Term n) : Fin 1 → Term n := Fin.cases (request a r k d) Fin.elim0

structure Fields (Δ : List (Formula n)) (xs : Fin 1 → Term n) (a r k d : Term n) where
  formula : Proof Δ (.eq (.app formulaP xs) a)
  rem : Proof Δ (.eq (.app remP xs) r)
  data : Proof Δ (.eq (.app envP xs) k)
  depth : Proof Δ (.eq (.app depthP xs) d)

def fields (a r k d : Term n) : Fields Δ (args a r k d) a r k d := by
  let xs := args a r k d
  have e : Proof Δ (.eq (.app .rightCode xs) (Rename.key r (Rename.key k d))) := pairFields.right _ _
  have z := (unaryComp .rightCode _ xs e).eqTrans (pairFields.right _ _)
  exact ⟨pairFields.left _ _, (unaryComp .leftCode _ xs e).eqTrans (pairFields.left _ _),
    (unaryComp .leftCode _ xs z).eqTrans (pairFields.left _ _),
    (unaryComp .rightCode _ xs z).eqTrans (pairFields.right _ _)⟩

def build {xs : Fin 1 → Term n} {f g h i : Program 1} {a r k d : Term n}
    (u : Proof Δ (.eq (.app f xs) a)) (v : Proof Δ (.eq (.app g xs) r))
    (w : Proof Δ (.eq (.app h xs) k)) (z : Proof Δ (.eq (.app i xs) d)) :
    Proof Δ (.eq (.app (packP f g h i) xs) (request a r k d)) :=
  binaryComp .pairCode _ _ xs u (binaryComp .pairCode _ _ xs v (binaryComp .pairCode _ _ xs w z))

def resultEq {xs : Fin 1 → Term n} {a r k d x : Term n} {p : Program 1}
    (h : Fields Δ xs a r k d) (e : Proof Δ (.eq (.app p xs) x)) :
    Proof Δ (.eq (.app (testResult s p) xs) (result s x r k d)) :=
  binaryComp scopedZF _ _ xs (unaryComp s.width _ xs h.depth)
    (binaryComp (paramCourse (Renaming.step s.indexMap)) _ _ xs
      (binaryComp .pairCode _ _ xs e h.rem) h.data)

def value (a r k d : Term n) :=
  Term.ternary .ifZero (.binary .sub a r)
    (.ternary .ifZero (.binary scopedZF d a) .one
      (.ternary .ifZero (result s a r k d) .zero .one)) .one

def openTest (a r k d : Term n) :
    Proof Δ (.eq (.unary (test s) (request a r k d)) (value s a r k d)) := by
  let xs := args a r k d
  have h := fields (Δ := Δ) a r k d
  have yes := oneEq (Δ := Δ) xs
  exact ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs h.formula h.rem)
    (ternaryComp .ifZero _ _ _ xs (binaryComp scopedZF _ _ xs h.depth h.formula) yes
      (ternaryComp .ifZero _ (.zero 1) _ xs (resultEq s h h.formula) (.equation (.zero xs)) yes)) yes

end TreeScan.Lift
end TimeTravelZF.Aux.Replay.Numeric.Internal
