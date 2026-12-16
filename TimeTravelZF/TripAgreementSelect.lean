import TimeTravelZF.TripAgreementSealCopy

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Rows
open Inputs

/-- A list of source indices may drop, repeat or permute slots.
Checking lookup against a successor distinguishes missing entries from zero. -/
def lookupTest : Program 2 :=
  let i := leftCode.apply₁ (.proj 0 : Program 2)
  let x := leftCode.apply₁ (rightCode.apply₁ (.proj 0 : Program 2))
  equalP (Lists.lookup.apply₂ (.proj 1) i) (succ.apply₁ x)

def selects (h g t : Term n) := aligned lookupTest g h t t

def lookupEq (g i x y : Term n) :
    Proof Δ (.eq (.binary lookupTest (pair i (pair x y)) g)
      (compareHead (.binary Lists.lookup g i) (.unary .succ x) .zero)) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i (pair x y)) (Fin.cases g Fin.elim0)
  have p : Proof Δ (.eq (.app (.proj 0) ys) (pair i (pair x y))) := .equation (.proj 0 ys)
  have idx := (unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)
  have data := (unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)
  have a := (unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _)
  exact Orient.equalEq (binaryComp Lists.lookup (.proj 1) _ ys (.equation (.proj 1 ys)) idx)
    (unaryComp .succ _ ys a)

def emptySelection (g : Term n) : Proof Δ (selects .zero g .zero) :=
  initial _ _

def lookupRow (hit : Proof Δ (Travel.slot g i x)) :
    Proof Δ (row lookupTest g i x x) := by
  have z := diffSelf (Δ := Δ) (.unary .succ x)
  have e := (mapTwo .sub (.refl _) hit).eqTrans z
  have r := (mapTwo .sub hit (.refl _)).eqTrans z
  exact (lookupEq g i x x).eqTrans ((mapThree .ifZero e
    ((mapThree .ifZero r (.refl .one) (.refl .zero)).eqTrans (zeroBranch _ _))
    (.refl .zero)).eqTrans (zeroBranch _ _))

def choose (tail : Proof Δ (selects h g t)) (hit : Proof Δ (Travel.slot g i x)) :
    Proof Δ (selects (push i h) g (push x t)) :=
  Inputs.extend tail (lookupRow hit)

def selected (ok : Proof Δ (selects h g t)) (lt : Proof Δ (inRange h i)) :
    Proof Δ (Travel.slot g (Env.get h i) (Env.get t i)) :=
  headOrTail ((lookupEq g (Env.get h i) (Env.get t i) (Env.get t i)).symmEq.eqTrans (atRow ok lt))
    (.impIntro assumeEq) (.impIntro (.absurd (.impElim (.succNotZero .zero) (Proof.symmEq assumeEq))))
end Rows

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
