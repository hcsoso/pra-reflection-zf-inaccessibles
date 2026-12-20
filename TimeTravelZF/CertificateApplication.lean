import TimeTravelZF.CertificateClassify

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}


def argsOk (w x a : Term n) := Formula.eq (counted Expression.step x w) (.unary .succ a)
def symbolOk (a f : Term n) := Formula.eq (.binary Symbol.valid f a) .one
def appCode (a f x : Term n) := cons .one (cons a (cons f x))

def nilArgs (w : Term n) : Proof Δ (argsOk w .zero .zero) := by
  let xs := env Expression.step .zero w
  exact lastAt Expression.classify (k := Symbol.listCheck)
    (takeZero X (constNat 2 1) _ xs (sourceAt _ _ _) (constantAt 1 xs))

def consArgs (u : Proof Δ (expression w x)) (v : Proof Δ (argsOk w y a)) :
    Proof Δ (argsOk w (cons x y) (.unary .succ a)) := by
  let z := cons x y
  let xs := env Expression.step z w
  have i := sourceAt (Δ := Δ) Expression.step z w
  have d := depthAt (Δ := Δ) Expression.step z w
  have l := prior (MP.left i) d (WidthScan.less w (leftBound _ _))
  have r := prior (MP.right i) d (WidthScan.less w (rightBound _ _))
  have e := (unaryComp .leftCode _ xs l).eqTrans
    ((unaryComp .leftCode _ (slots x w) (.refl (.binary (scan Expression.step) x w))).symmEq.eqTrans u)
  have h := (unaryComp .rightCode _ xs r).eqTrans v
  refine lastAt Expression.classify (k := Symbol.listCheck) ?_
  refine takeSucc X (constNat 2 1) _ xs (i.eqTrans (nodeEq _ _)) ?_
  exact matched e (constantAt 1 xs)
    (takeSucc _ (.zero 2) _ xs h (unaryComp .succ _ xs h))

def applicationOk (u : Proof Δ (symbolOk a z)) (v : Proof Δ (argsOk w x a)) :
    Proof Δ (expression w (appCode a z x)) := by
  let y := appCode a z x
  let xs := env Expression.step y w
  have i := sourceAt (Δ := Δ) Expression.step y w
  have d := depthAt (Δ := Δ) Expression.step y w
  have ar := MP.left (MP.right i)
  have c := MP.right (MP.right i)
  have b := rightBound (Δ := Δ) .one (cons a (cons z x))
  have b' := TreeScan.extendBound (withinPrev b) (rightBound _ _)
  have r := prior (MP.right c) d (WidthScan.less w
    (TreeScan.extendBound (withinPrev b') (rightBound _ _)))
  have e := (binaryComp Symbol.valid _ _ xs (MP.left c) ar).eqTrans u
  have h := (unaryComp .rightCode _ xs r).eqTrans v
  refine firstAt (f := Expression.classify) Symbol.listCheck ?_
  refine takeSucc X (.zero 2) _ xs (i.eqTrans (nodeEq _ _)) ?_
  refine branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 ?_)
  exact takeSucc Symbol.children (.zero 2) _ xs (c.eqTrans (nodeEq _ _))
    (matched e (constantAt 1 xs) (matched h (unaryComp .succ _ xs ar) (constantAt 1 xs)))

end TimeTravelZF.Arithmetic.Certificate.Assembly