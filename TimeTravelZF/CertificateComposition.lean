import TimeTravelZF.CertificateHistoryPlan

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Fuel
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

variable {g p q : Term n}
def vector (w x a : Term n) := Formula.eq (counted Symbol.step x w) (.unary .succ a)
def compose (a f x : Term n) := cons (.numeral 3) (cons a (cons f x))

def nilVector (w : Term n) : Proof Δ (vector w .zero .zero) := by
  let xs := env Symbol.step .zero w
  exact lastAt Symbol.classify (k := Symbol.listCheck)
    (takeZero X (constNat 2 1) _ xs (sourceAt _ _ _) (constantAt 1 xs))

def consVector (u : Proof Δ (symbolOk w x)) (v : Proof Δ (vector w y a)) :
    Proof Δ (vector w (cons x y) (.unary .succ a)) := by
  let z := cons x y
  let xs := env Symbol.step z w
  have i := sourceAt (Δ := Δ) Symbol.step z w
  have d := depthAt (Δ := Δ) Symbol.step z w
  have l := prior (MP.left i) d (WidthScan.less w (leftBound _ _))
  have r := prior (MP.right i) d (WidthScan.less w (rightBound _ _))
  have e := (unaryComp .leftCode _ xs l).eqTrans
    ((unaryComp .leftCode _ (slots x w) (.refl (.binary (scan Symbol.step) x w))).symmEq.eqTrans u)
  have h := (unaryComp .rightCode _ xs r).eqTrans v
  refine lastAt Symbol.classify (k := Symbol.listCheck) ?_
  refine takeSucc X (constNat 2 1) _ xs (i.eqTrans (nodeEq _ _)) ?_
  exact matched e (constantAt 1 xs)
    (takeSucc _ (.zero 2) _ xs h (unaryComp .succ _ xs h))


def compOk (u : Proof Δ (symbolOk a z)) (v : Proof Δ (vector w x a))
    (small : Proof Δ (lower (compose a z x) (.unary .succ z)) →
      Proof Δ (lower (WidthScan.key (compose a z x) w) (.unary .succ (WidthScan.key z a)))) :
    Proof Δ (symbolOk w (compose a z x)) := by
  let y := compose a z x
  let xs := env Symbol.step y w
  have i := sourceAt (Δ := Δ) Symbol.step y w
  have d := depthAt (Δ := Δ) Symbol.step y w
  have ar := MP.left (MP.right i)
  have c := MP.right (MP.right i)
  have b := rightBound (Δ := Δ) (.numeral 3) (cons a (cons z x))
  have b' := TreeScan.extendBound (withinPrev b) (rightBound _ _)
  have r := prior (MP.right c) d (WidthScan.less w
    (TreeScan.extendBound (withinPrev b') (rightBound _ _)))
  have bound := TreeScan.extendBound (withinPrev b') (leftBound _ _)
  have l := prior (MP.left c) ar (small bound)
  have e := (unaryComp .leftCode _ xs l).eqTrans
    ((unaryComp .leftCode _ (slots z a) (.refl (.binary (scan Symbol.step) z a))).symmEq.eqTrans u)
  have h := (unaryComp .rightCode _ xs r).eqTrans v
  refine firstAt (f := Symbol.classify) Symbol.listCheck ?_
  refine takeSucc X (.zero 2) _ xs (i.eqTrans (nodeEq _ _)) ?_
  refine branchSkip (i := 0) (j := 3) (by decide) _ (branchSkip (i := 1) (by decide) _
    (branchSkip (i := 2) (by decide) _ (branchHit _ 3 ?_)))
  exact takeSucc Symbol.children (.zero 2) _ xs (c.eqTrans (nodeEq _ _))
    (matched e (constantAt 1 xs) (matched h (unaryComp .succ _ xs ar) (constantAt 1 xs)))

def unary (j : Nat) (x : Term n) := compose .one (.numeral j) (cons x .zero)
def binary (j : Nat) (x y : Term n) := compose (.numeral 2) (.numeral j) (cons x (cons y .zero))

def oneOk (f : Program 1) (h : Proof Δ (symbolOk .one x)) :
    Proof Δ (symbolOk .one (unary (program f) x)) :=
  compOk (fixedSymbol f) (consVector h (nilVector .one)) (WidthScan.less .one)
def twoOk (f : Program 2) (h : Proof Δ (symbolOk .one x)) (r : Proof Δ (symbolOk .one y)) :
    Proof Δ (symbolOk .one (binary (program f) x y)) :=
  compOk (fixedSymbol f) (consVector h (consVector r (nilVector .one))) (WidthScan.deeper .one)

end TimeTravelZF.Arithmetic.Certificate.Fuel