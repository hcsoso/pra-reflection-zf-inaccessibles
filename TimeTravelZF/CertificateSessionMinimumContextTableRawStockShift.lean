import TimeTravelZF.CertificateSessionMinimumContextTableRawStockPoint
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

namespace Raised
open Partial (protectSlot zeroSlot request)


def law (x w : Term n) :=
  Formula.eq (Eval.atCode (.unary liftNumber x) w) (Eval.atCode x (tl w))

def variableAt (w : Term n) (e : Proof Δ (.eq (hd x) .zero)) : Proof Δ (law x w) := by
  have i := Travel.Agreement.ProofTree.Depth.Shift.first (Δ := Δ) x
  have t := (firstEq i).eqTrans e
  have l : Proof Δ (.eq (.unary liftNumber x) (tagTerm 0 (Travel.plus (tl x) .one))) :=
    (Unary.courseEq Travel.Agreement.ProofTree.Depth.Shift.step x).eqTrans (binaryComp .nodeCode _ _ _ t
      (takeLt 0 _ t (binaryComp .add _ _ _ (moreEq i) (numeralEquation _ 1))))
  have j := Eval.first (Δ := Δ) x (tl w)
  have r : Proof Δ (.eq (Eval.atCode x (tl w)) (Env.get (tl w) (tl x))) :=
    (courseEquation Eval.step x _).eqTrans (takeLt 0 _ ((firstEq j).eqTrans e)
      (binaryComp getDefault (.proj 2) _ (Eval.inputs x _) (.equation (.proj 2 _)) (moreEq j)))
  have q := (addSucc (Δ := Δ) (tl x) .zero).eqTrans (mapOne .succ (addZero _))
  have f : Proof Δ (.eq (Env.get w (.unary .succ (tl x))) (Env.get (tl w) (tl x))) := by
    refine Orient.split (Formula.eq w .zero) ?_ ?_
    · have hz : Proof (Formula.eq w .zero :: Δ) (.eq w .zero) := assumeEq
      have v := (mapOne .rightCode ((mapOne .pred hz).eqTrans predZero)).eqTrans
        Inaccessible.Deduction.Target.rightZero
      exact (Env.readMap hz _).eqTrans ((Env.empty _).eqTrans
        ((Env.empty _).symmEq.eqTrans (Env.readMap v.symmEq _)))
    · have hw : Proof (nonzeroTerm w :: Δ) (nonzeroTerm w) := .logical (.premise .zero)
      exact (Env.readMap (PairRange.nonempty hw).symmEq _).eqTrans (Env.next _ _ _)
  exact (mapTwo numberValue l (.refl _)).eqTrans ((Eval.variableEq _ _).eqTrans
    ((mapTwo getDefault (.refl _) q).eqTrans (f.eqTrans r.symmEq)))

def zero (x w : Term n) : Proof Δ (law (tagTerm 1 x) w) :=
  (mapTwo numberValue (Travel.Agreement.ProofTree.Depth.Shift.zeroEq x) (.refl _)).eqTrans
    ((Eval.zeroEq _ _).eqTrans (Eval.zeroEq _ _).symmEq)

def succ (h : Proof Δ (law x w)) : Proof Δ (law (tagTerm 2 x) w) :=
  (mapTwo numberValue (Travel.Agreement.ProofTree.Depth.Shift.succEq x) (.refl _)).eqTrans
    ((Eval.succEq _ _).eqTrans ((mapOne .succ h).eqTrans (Eval.succEq _ _).symmEq))

def plus (h : Proof Δ (law x w)) (f : Proof Δ (law y w)) :
    Proof Δ (law (joinCode 3 x y) w) :=
  (mapTwo numberValue (Travel.Agreement.ProofTree.Depth.Shift.pairEq 0 x y) (.refl _)).eqTrans
    ((Eval.addEq _ _ _).eqTrans ((mapTwo .add h f).eqTrans (Eval.addEq _ _ _).symmEq))

def skip {i : Nat} {p q : Program 2} (z : Program 2) {xs : Fin 2 → Term n}
    (l : Proof Δ (Internal.lower d (.numeral i))) (e : Proof Δ (.eq (.app p xs) d))
    (h : Proof Δ (.eq (.app q xs) a)) :
    Proof Δ (.eq (.app (ifLt p (constNat 2 i) z q) xs) a) :=
  takeZero _ _ _ xs ((binaryComp .sub _ _ xs (numeralEquation xs i) e).eqTrans
    (Commute.boundZero l)) h

def high (hi : Proof Δ (Internal.lower d (.numeral 4))) (x y w : Term n) :
    Proof Δ (.eq (Eval.atCode (node d x y) w) (.binary .mul (Eval.atCode x w) (Eval.atCode y w))) := by
  let t := node d x y
  let ys := Eval.inputs t w
  have t3 := withinPrev hi
  have t2 := withinPrev t3
  have t1 := withinPrev t2
  have j := Eval.first (Δ := Δ) t w
  have k := (firstEq j).eqTrans (headEq _ _)
  have u := (moreEq j).eqTrans (tailEq _ _)
  have c := Eval.get ((unaryComp .leftCode _ ys u).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have v := Eval.get ((unaryComp .rightCode _ ys u).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  exact (courseEquation Eval.step t w).eqTrans
      (Number.skip _ t1 k (Number.skip _ t2 k (Number.skip _ t3 k
        (Number.skip _ hi k (binaryComp .mul _ _ ys c v)))))

def times (hi : Proof Δ (Internal.lower d (.numeral 4)))
    (h : Proof Δ (law x w)) (f : Proof Δ (law y w)) :
    Proof Δ (law (node d x y) w) := by
  let t := node d x y
  let xs := Travel.Agreement.ProofTree.Depth.Shift.inputs t
  have i := Travel.Agreement.ProofTree.Depth.Shift.first (Δ := Δ) t
  have k := (firstEq i).eqTrans (headEq _ _)
  have z := (moreEq i).eqTrans (tailEq _ _)
  have l := (ternaryComp .readTable _ (.proj 1) _ _ i (.equation (.proj 1 _))
    ((unaryComp .leftCode _ _ z).eqTrans (pairFields.left _ _))).eqTrans (leftRead Travel.Agreement.ProofTree.Depth.Shift.step _ _ _)
  have r := (ternaryComp .readTable _ (.proj 1) _ _ i (.equation (.proj 1 _))
    ((unaryComp .rightCode _ _ z).eqTrans (pairFields.right _ _))).eqTrans (rightRead Travel.Agreement.ProofTree.Depth.Shift.step _ _ _)
  have t3 := withinPrev hi
  have t2 := withinPrev t3
  have t1 := withinPrev t2
  have p : Proof Δ (.eq (.unary liftNumber t) (node d (.unary liftNumber x) (.unary liftNumber y))) :=
    (Unary.courseEq Travel.Agreement.ProofTree.Depth.Shift.step t).eqTrans (binaryComp .nodeCode _ _ _ k
      (skip _ t1 k (skip _ t2 k (skip _ t3 k (binaryComp .pairCode _ _ _ l r)))))
  exact (mapTwo numberValue p (.refl _)).eqTrans ((high hi _ _ _).eqTrans
    ((mapTwo .mul h f).eqTrans (high hi _ _ _).symmEq))
def code := Descent.normalize (Test.code (law (.var 0) (.var 1)))
theorem sub (x w : Term n) :
    (law (.var 0) (.var 1)).subst (slots x w) = law x w := by
  simp only [law,tl,Eval.atCode,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst]
  rfl

def give (h : Proof Δ (law x w)) : Proof Δ (Prefix.holds code x w) := by
  rw [← sub] at h
  exact Descent.give ((Test.correct _ (.eq _ _)).give h)
def take (h : Proof Δ (Prefix.holds code x w)) : Proof Δ (law x w) := by
  rw [← sub]
  exact (Test.correct _ (.eq _ _)).take (Descent.take h)

def transfer (e : Proof Δ (.eq x y)) (h : Proof Δ (law x w)) : Proof Δ (law y w) :=
  (mapTwo numberValue (mapOne liftNumber e.symmEq) (.refl _)).eqTrans (h.eqTrans
    (mapTwo numberValue e (.refl _)))

def live (p : Proof Δ (.eq (hd x) (.unary .succ d))) : Proof Δ (nonzeroTerm x) := by
  refine .impIntro (.impElim (.succNotZero _) ((PRA.under _ p.symmEq).eqTrans ?_))
  exact (mapOne .leftCode ((mapOne .pred assumeEq).eqTrans predZero)).eqTrans leftZero

def next (e : Proof Δ (.eq (hd x) (.numeral 2))) (h : Proof Δ (Prefix.below code x w)) :
    Proof Δ (law x w) := by
  have a := PairRange.nonempty (live e)
  have l := Prefix.get code h (replaceBound a (.refl _) (bodySmaller _ _))
  exact transfer ((mapTwo .nodeCode e.symmEq (.refl _)).eqTrans a) (succ (take l))

def sides (e : Proof Δ (.eq (hd x) (.unary .succ d))) (h : Proof Δ (Prefix.below code x w)) :
    Proof Δ (.conj (law (lhs x) w) (law (rhs x) w)) := by
  have a := TreeScan.rebuild (live e)
  exact .conjIntro (take (Prefix.get code h (replaceBound a (.refl _) (leftSmaller _ _ _))))
    (take (Prefix.get code h (replaceBound a (.refl _) (rightSmaller _ _ _))))

def raise (h : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (.unary .succ x) (.unary .succ y)) :=
  withinOf ((succAdd _ _).eqTrans (mapOne .succ h))

def step : Prefix.Step code := by
  intro n Γ x w h
  apply give
  refine casesOf (zeroCases (hd x)) (variableAt w assumeEq) ?_
  let a := Term.unary .pred (hd x)
  have e : Proof (Formula.eq (hd x) (.unary .succ a) :: Γ) (.eq (hd x) (.unary .succ a)) := assumeEq
  refine casesOf (zeroCases a) ?_ ?_
  · have i := (PRA.under (.eq a .zero) e).eqTrans (mapOne .succ assumeEq)
    exact transfer ((mapTwo .nodeCode i.symmEq (.refl _)).eqTrans (PairRange.nonempty (live i))) (zero _ _)
  let b := Term.unary .pred a
  have f := (PRA.under (.eq a (.unary .succ b)) e).eqTrans (mapOne .succ assumeEq)
  have h₂ := PRA.under (.eq a (.unary .succ b)) (PRA.under (.eq (hd x) (.unary .succ a)) h)
  refine casesOf (zeroCases b) ?_ ?_
  · exact next ((PRA.under _ f).eqTrans (mapOne .succ (mapOne .succ assumeEq))) (PRA.under _ h₂)
  let c := Term.unary .pred b
  have g := (PRA.under (.eq b (.unary .succ c)) f).eqTrans (mapOne .succ (mapOne .succ assumeEq))
  have h₃ := PRA.under (.eq b (.unary .succ c)) h₂
  have v := sides g h₃
  have pair := TreeScan.rebuild (live g)
  refine casesOf (zeroCases c) ?_ ?_
  · have k := (PRA.under (.eq c .zero) g).eqTrans (mapOne .succ (mapOne .succ (mapOne .succ assumeEq)))
    exact transfer ((mapTwo .nodeCode k.symmEq (.refl _)).eqTrans (PRA.under _ pair))
      (PRA.under _ (plus v.conjLeft v.conjRight))
  · have k := (PRA.under (.eq c (.unary .succ (.unary .pred c))) g).eqTrans
      (mapOne .succ (mapOne .succ (mapOne .succ assumeEq)))
    exact transfer ((mapTwo .nodeCode k.symmEq (.refl _)).eqTrans (PRA.under _ pair))
      (times (raise (raise (raise (raise (withinOf ((addComm .zero _).eqTrans (addZero _)))))))
        (PRA.under _ v.conjLeft) (PRA.under _ v.conjRight))


def shifted (w a b : Term n) :
    Proof Δ (.eq (Number.val (Env.extended true w b) (.unary liftNumber a)) (Number.val w a)) :=
  (take (Prefix.run code step a (Env.nums (Env.extended true w b)))).eqTrans
    (mapTwo numberValue (.refl _) ((mapOne .rightCode
      (mapOne .pred (Env.extendEq true w b).conjRight)).eqTrans (tailEq _ _)))

end Raised
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.Joint.Stock.RawLeaf
