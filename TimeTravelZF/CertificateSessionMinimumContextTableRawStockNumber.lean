import TimeTravelZF.CertificateSessionMinimumContextTableRawStockVisit
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
open Program PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering TreeScan.Library
open TreeScan.Travel TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {x y z w a b d g : Term n}
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
set_option pp.maxSteps 130
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan

namespace Number
open Partial (protectSlot zeroSlot request)
def law (x w : Term n) :=
  Formula.eq (.binary Partial.closeCode x (request 0 w)) (tagTerm 0 (Eval.atCode x w))

def slot (a w : Term n) : Proof Δ (.eq (.binary protectSlot a (request 0 w))
    (tagTerm 0 (Env.get w a))) := by
  let ys := slots a (request 0 w)
  have e : Proof Δ (.eq (.app (.proj 0) ys) a) := .equation (.proj 0 ys)
  have f : Proof Δ (.eq (.app (.proj 1) ys) (request 0 w)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys f).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys f).eqTrans (pairFields.right _ _)
  have diff := (binaryComp .sub _ _ ys l e).eqTrans (zeroSub _)
  have out := (binaryComp .sub _ _ ys e l).eqTrans (subZero _)
  exact takeZero _ _ _ ys diff (fixedEq 0 (binaryComp getDefault _ _ ys r out))

def variableAt (w : Term n) (e : Proof Δ (.eq (hd x) .zero)) : Proof Δ (law x w) := by
  let m := request 0 w
  let f := Partial.step protectSlot zeroSlot
  let xs := Partial.inputs protectSlot zeroSlot x m
  have i := Partial.first (Δ := Δ) protectSlot zeroSlot x m
  have j := Eval.first (Δ := Δ) x w
  have l : Proof Δ (.eq (.binary Partial.closeCode x m) (.binary protectSlot (tl x) m)) :=
    (courseEquation f x m).eqTrans (takeLt 0 _ ((firstEq i).eqTrans e)
      (binaryComp protectSlot _ (.proj 2) xs (moreEq i) (.equation (.proj 2 xs))))
  have r : Proof Δ (.eq (Eval.atCode x w) (Env.get w (tl x))) :=
    (courseEquation Eval.step x w).eqTrans (takeLt 0 _ ((firstEq j).eqTrans e)
      (binaryComp getDefault (.proj 2) _ (Eval.inputs x w) (.equation (.proj 2 _)) (moreEq j)))
  exact l.eqTrans ((slot _ _).eqTrans (mapTwo .nodeCode (.refl _) r.symmEq))

def zero (x w : Term n) : Proof Δ (law (tagTerm 1 x) w) := by
  let ys := slots x (request 0 w)
  exact (Partial.highEq protectSlot zeroSlot _ _).eqTrans
    ((fixedEq 0 (.equation (.zero ys))).eqTrans (mapTwo .nodeCode (.refl _) (Eval.zeroEq x w).symmEq))

def succ (h : Proof Δ (law x w)) : Proof Δ (law (tagTerm 2 x) w) :=
  (Partial.succEq protectSlot zeroSlot (t := .lit (Eval.atCode x w)) h).eqTrans
    (mapTwo .nodeCode (.refl _) (Eval.succEq x w).symmEq)

def plus (h : Proof Δ (law x w)) (f : Proof Δ (law y w)) :
    Proof Δ (law (joinCode 3 x y) w) :=
  (Partial.binEq protectSlot zeroSlot false (t := .lit (Eval.atCode x w))
    (u := .lit (Eval.atCode y w)) h f).eqTrans
    (mapTwo .nodeCode (.refl _) (Eval.addEq x y w).symmEq)

def skip {i : Nat} {p q : Program 3} (z : Program 3) {xs : Fin 3 → Term n}
    (l : Proof Δ (Internal.lower d (.numeral i))) (e : Proof Δ (.eq (.app p xs) d))
    (h : Proof Δ (.eq (.app q xs) a)) :
    Proof Δ (.eq (.app (ifLt p (constNat 3 i) z q) xs) a) :=
  takeZero _ _ _ xs ((binaryComp .sub _ _ xs (numeralEquation xs i) e).eqTrans
    (Commute.boundZero l)) h

def times (hi : Proof Δ (Internal.lower d (.numeral 4)))
    (h : Proof Δ (law x w)) (f : Proof Δ (law y w)) :
    Proof Δ (law (node d x y) w) := by
  let t := node d x y
  let m := request 0 w
  let xs := Partial.inputs protectSlot zeroSlot t m
  let ys := Eval.inputs t w
  have t3 := withinPrev hi
  have t2 := withinPrev t3
  have t1 := withinPrev t2
  have i := Partial.first (Δ := Δ) protectSlot zeroSlot t m
  have tag := (firstEq i).eqTrans (headEq _ _)
  have val := (moreEq i).eqTrans (tailEq _ _)
  have a := Partial.get ((unaryComp .leftCode _ xs val).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have b := Partial.get ((unaryComp .rightCode _ xs val).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  have r := Partial.combineEq true (t := .lit (Eval.atCode x w)) (u := .lit (Eval.atCode y w))
    (a.eqTrans h) (b.eqTrans f)
  have l : Proof Δ (.eq (.binary Partial.closeCode t m)
      (tagTerm 0 (.binary .mul (Eval.atCode x w) (Eval.atCode y w)))) :=
    (courseEquation (Partial.step protectSlot zeroSlot) t m).eqTrans
      (skip _ t1 tag (skip _ t2 tag (skip _ t3 tag (skip _ hi tag r))))
  have j := Eval.first (Δ := Δ) t w
  have k := (firstEq j).eqTrans (headEq _ _)
  have u := (moreEq j).eqTrans (tailEq _ _)
  have c := Eval.get ((unaryComp .leftCode _ ys u).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have v := Eval.get ((unaryComp .rightCode _ ys u).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  have p : Proof Δ (.eq (Eval.atCode t w) (.binary .mul (Eval.atCode x w) (Eval.atCode y w))) :=
    (courseEquation Eval.step t w).eqTrans
      (skip _ t1 k (skip _ t2 k (skip _ t3 k (skip _ hi k (binaryComp .mul _ _ ys c v)))))
  exact l.eqTrans (mapTwo .nodeCode (.refl _) p.symmEq)

end Number
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
