import TimeTravelZF.CertificateLaunchBranch

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel (plus)
open TreeScan.Travel.Grid (offset)
open Fuel (compose)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

/-- The paired payload pays for the arity used when descending to the head
of a composition. The arity need not be bounded by the current width. -/
def capacity (x y : Term n) : Proof Δ (lower (cons x y) (.unary .succ (plus y x))) := by
  let t := Term.ternary .ifZero (.binary .sub y x) (sq x) (.binary .mul y (.unary .pred y))
  have r : Proof Δ (.eq (rightGap x y) (plus t x)) := selectAdd _ _ _ _
  have e := (nodeRightGap (Δ := Δ) x y).eqTrans ((mapTwo .add r (.refl _)).eqTrans
    ((addAssoc t x _).eqTrans (mapTwo .add (.refl t)
      ((addComm x _).eqTrans (succAdd y x)))))
  exact withinOf ((addComm _ _).eqTrans e.symmEq)

def headBound (w a z x : Term n) (h : Proof Δ (lower (compose a z x) (.unary .succ z))) :
    Proof Δ (lower (WidthScan.key (compose a z x) w) (.unary .succ (WidthScan.key z a))) := by
  let b := compose a z x
  have r := rightBound (Δ := Δ) (.numeral 3) (cons a (cons z x))
  have e := TreeScan.extendBound (withinPrev r) (capacity a (cons z x))
  have m := TreeScan.extendBound (withinPrev e) (WidthScan.addRight a (leftBound z x))
  have t := TreeScan.extendBound (withinOf (Proof.refl (Δ := Δ) (plus b w))) m
  exact TreeScan.Compare.smaller h (TreeScan.extendBound
    (withinPrev (WidthScan.addRight (plus b w) h)) (offset z t))

def composition (h : Proof Δ (symbolOk a z)) (v : Proof Δ (Fuel.vector w x a)) :
    Proof Δ (symbolOk w (compose a z x)) :=
  Fuel.compOk h v (headBound _ _ _ _)

def down (h : Proof Δ (lower x (.unary .succ y))) (w : Term n) :
    Proof Δ (lower (WidthScan.key x (.unary .succ w)) (.unary .succ (WidthScan.key y w))) := by
  have r := TreeScan.replaceBound (addSucc x w).symmEq (.refl _) (withinNext (withinSelf (Δ := Δ) (plus x w)))
  have s := TreeScan.extendBound r (WidthScan.addRight w h)
  exact TreeScan.Compare.smaller h (TreeScan.extendBound
    (withinPrev (WidthScan.addRight (plus x (.unary .succ w)) h)) (offset y s))

def recursion (x y : Term n) := cons (.numeral 4) (cons x y)

def recOk (h : Proof Δ (symbolOk w x))
    (g : Proof Δ (symbolOk (.unary .succ (.unary .succ w)) y)) :
    Proof Δ (symbolOk (.unary .succ w) (recursion x y)) := by
  let z := recursion x y
  let v := Term.unary .succ w
  let xs := env Symbol.step z v
  have i := sourceAt (Δ := Δ) Symbol.step z v
  have d := depthAt (Δ := Δ) Symbol.step z v
  have c := MP.right i
  have p := (unaryComp .pred _ xs d).eqTrans (predSucc w)
  have l := prior (MP.left c) p (down (Lifting.ltL _ _ _) w)
  have r := prior (MP.right c) (unaryComp .succ _ xs d) (WidthScan.deeper v (Lifting.ltR _ _ _))
  have e := (unaryComp .leftCode _ xs l).eqTrans
    ((unaryComp .leftCode _ (slots x w) (.refl (.binary (scan Symbol.step) x w))).symmEq.eqTrans h)
  have u := (unaryComp .leftCode _ xs r).eqTrans
    ((unaryComp .leftCode _ (slots y (.unary .succ v))
      (.refl (.binary (scan Symbol.step) y (.unary .succ v)))).symmEq.eqTrans g)
  refine firstAt (f := Symbol.classify) Symbol.listCheck ?_
  refine takeSucc X (.zero 2) _ xs (i.eqTrans (nodeEq _ _)) ?_
  refine branchSkip (i := 0) (j := 4) (by decide) _ (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _ (branchSkip (i := 3) (by decide) _ (branchHit _ 4 ?_))))
  exact takeSucc W (.zero 2) _ xs d (takeSucc Symbol.tail (.zero 2) _ xs
    (c.eqTrans (nodeEq _ _)) (matched e (constantAt 1 xs)
      (matched u (constantAt 1 xs) (constantAt 1 xs))))

end TimeTravelZF.Arithmetic.Certificate.Parameter
