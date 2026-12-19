import TimeTravelZF.BoundaryHistoryLength
import TimeTravelZF.InaccessibleInduction
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve.History
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c N p t h : Term n}

/-- A positive distance in the annotated history is a proper extension
in the numerical language of the maximality scheme. -/
def properDistance (e : Proof Δ (extendsBy x y (.unary .succ d))) :
    Proof Δ (.eq (.binary Inaccessible.proper x y) .one) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  have a := unaryComp Lists.size (.proj 0) xs (Proof.equation (Δ := Δ) (.proj 0 xs))
  have b := unaryComp Lists.size (.proj 1) xs (Proof.equation (Δ := Δ) (.proj 1 xs))
  have eq := Proof.conjRight e
  have lt : Proof Δ (Internal.lower (size y) (.unary .succ (size x))) :=
    withinOf ((succAdd _ d).eqTrans ((addSucc _ d).symmEq.eqTrans eq.symmEq))
  have diff := (binaryComp .sub _ _ xs b a).eqTrans
    ((mapTwo .sub eq (.refl _)).eqTrans (cancelFirst _ _))
  exact Orient.selectYes (lessTest a b lt) (Orient.equalYes
    ((binaryComp Lists.drop _ (.proj 1) xs diff (.equation (.proj 1 xs))).eqTrans (.conjLeft e))
    (.equation (.proj 0 xs)))

def properSnoc (x m : Term n) :
    Proof Δ (.eq (.binary Inaccessible.proper x (.binary Zero.PR.snocCode x m)) .one) := by
  have e := snocEq (Δ := Δ) x m
  exact properDistance (d := .zero) (.conjIntro
    ((mapTwo Lists.drop (.refl _) e).eqTrans ((dropCons _ _ _).eqTrans (dropZero _)))
    ((mapOne Lists.size e).eqTrans ((sizeCons _ _).eqTrans
      ((mapOne .succ (addZero _).symmEq).eqTrans (addSucc _ _).symmEq))))

def tapeOf (f : Program 3) (b p i : Term n) :=
  historyTerm i (.unary .succ b) p Zero.PR.snocCode f

def properNext (f : Program 3) (b p i : Term n) :
    Proof Δ (.eq (.binary Inaccessible.proper (tapeOf f b p i) (tapeOf f b p (.unary .succ i))) .one) :=
  (mapTwo Inaccessible.proper (.refl _) (historyNext i _ _ _ _)).eqTrans (properSnoc _ _)

end TimeTravelZF.Inaccessible.Induction
