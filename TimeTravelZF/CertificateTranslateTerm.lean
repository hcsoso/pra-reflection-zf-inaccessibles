import TimeTravelZF.CertificateTranslate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Translation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


def sameEq (x y d : Term n) :
    Proof Δ (.eq (atomic (split .zero x y) d) (equals (arithmetic x d) (arithmetic y d))) := by
  let s := Target.atomStep
  let z := split .zero x y
  let xs := env s z d
  have w := depthAt (Δ := Δ) s z d
  refine (unfoldAt s z d).eqTrans (branchHit _ 0 ?_)
  exact wrapAt 1 (pairAt (binaryComp Target.termP _ _ xs (leftAt s .zero x y d) w)
    (binaryComp Target.termP _ _ xs (rightAt s .zero x y d) w))

def bin (j : Nat) (x y : Term n) :=
  appCode (.numeral 2) (.numeral j) (cons x (cons y .zero))

def smallerEq (x y d : Term n) :
    Proof Δ (.eq (atomic (split .one x y) d)
      (Assembly.neg (equals (bin (program .sub) (arithmetic y d) (arithmetic x d))
        (.numeral Base.Equations.literal)))) := by
  let s := Target.atomStep
  let z := split .one x y
  let xs := env s z d
  have w := depthAt (Δ := Δ) s z d
  have l := binaryComp Target.termP _ _ xs (leftAt s .one x y d) w
  have r := binaryComp Target.termP _ _ xs (rightAt s .one x y d) w
  have b := (constantAt (Coding.node 0 0) xs (Δ := Δ)).eqTrans (nodeNumeral 0 0)
  refine (unfoldAt s z d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ ?_)
  exact wrapAt 3 (pairAt (wrapAt 1 (pairAt (binaryAt (program .sub) r l)
    (constantAt Base.Equations.literal xs))) b)

def zeroEq (d : Term n) :
    Proof Δ (.eq (arithmetic (cons .one .zero) d) (.numeral Base.Equations.literal)) := by
  let s := Target.termStep
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_))
  exact constantAt _ _

def succEq (x d : Term n) :
    Proof Δ (.eq (arithmetic (cons (.numeral 2) x) d)
      (appCode .one (.numeral (program .succ)) (cons (arithmetic x d) .zero))) := by
  let s := Target.termStep
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 2) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchHit _ 2 ?_)))
  exact wrapAt 1 (wrapAt 1 (wrapAt (program .succ)
    (pairAt (fromTail s (.numeral 2) x d) (constantAt 0 _))))

def addEq (x y d : Term n) :
    Proof Δ (.eq (arithmetic (split (.numeral 3) x y) d)
      (bin (program .add) (arithmetic x d) (arithmetic y d))) := by
  let s := Target.termStep
  let i := Term.numeral (n := n) 3
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 3) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchHit _ 3 ?_))))
  exact binaryAt _ (fromLeft s i x y d) (fromRight s i x y d)

def mulEq (x y d : Term n) :
    Proof Δ (.eq (arithmetic (split (.numeral 4) x y) d)
      (bin (program .mul) (arithmetic x d) (arithmetic y d))) := by
  let s := Target.termStep
  let i := Term.numeral (n := n) 4
  refine (unfoldAt s _ d).eqTrans (branchSkip (i := 0) (j := 4) (by decide) _
    (branchSkip (i := 1) (by decide) _ (branchSkip (i := 2) (by decide) _
      (branchSkip (i := 3) (by decide) _ ?_))))
  exact binaryAt _ (fromLeft s i x y d) (fromRight s i x y d)

def localEq (x d : Term n) (lt : Proof Δ (.eq (.binary .sub d x) (.unary .succ a))) :
    Proof Δ (.eq (arithmetic (cons .zero x) d) (cons .zero x)) := by
  let s := Target.termStep
  let z := cons .zero x
  let xs := env s z d
  have i := MP.right (sourceAt (Δ := Δ) s z d)
  have g := binaryComp .sub W Target.raw xs (depthAt s z d) i
  refine (unfoldAt s z d).eqTrans (branchHit _ 0 ?_)
  exact pairAt (.equation (.zero xs)) (takeSucc _ _ _ xs (g.eqTrans lt) i)

def freeEq (x d : Term n) (ge : Proof Δ (.eq (.binary .sub d x) .zero)) :
    Proof Δ (.eq (arithmetic (cons .zero x) d) (cons .zero (.unary .succ x))) := by
  let s := Target.termStep
  let z := cons .zero x
  let xs := env s z d
  have i := MP.right (sourceAt (Δ := Δ) s z d)
  have g := binaryComp .sub W Target.raw xs (depthAt s z d) i
  refine (unfoldAt s z d).eqTrans (branchHit _ 0 ?_)
  exact pairAt (.equation (.zero xs)) (takeZero _ _ _ xs (g.eqTrans ge) (unaryComp .succ _ xs i))

end TimeTravelZF.Arithmetic.Certificate.Translation