import TimeTravelZF.CertificateLiftList

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Lifting
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

def classify (x w : Term n) (h : Proof Δ (expression w x)) :
    Proof Δ (gets Expression.step Expression.classify x w .one) :=
  (firstAt (Δ := Δ) (f := Expression.classify) Symbol.listCheck
    (.refl (.app Expression.classify (env Expression.step x w)))).symmEq.eqTrans h

def varBound (h : Proof Δ (expression w (cons .zero x))) :
    Proof Δ (lower w (.unary .succ x)) := by
  let s := Expression.step
  let z := cons .zero x
  let xs := env s z w
  let u := ifLt Symbol.tail W (constNat 2 1) (.zero 2)
  have i := sourceAt (Δ := Δ) s z w
  have e : Proof Δ (gets s Expression.classify z w (.app u xs)) :=
    takeSucc X (.zero 2) _ xs (i.eqTrans (nodeEq _ _)) (branchHit _ 0 (.refl _))
  have v := e.symmEq.eqTrans (classify _ _ h)
  have p := ternaryComp .ifZero _ (.zero 2) (constNat 2 1) xs
    (binaryComp .sub W Symbol.tail xs (depthAt (Δ := Δ) s z w) (MP.right i))
    (.equation (.zero xs)) (constantAt 1 xs)
  exact TreeScan.bigger (needLive (oneLive (p.symmEq.eqTrans v)))

def varCase (m d x : Term n) : Case m d (cons .zero x) termClaim := by
  intro Γ _
  let H := expression (room m d) (cons .zero x)
  have lt := varBound (Δ := H :: Γ) (x := x) (w := room m d) (.logical (.premise .zero))
  let r := Walk.ordinary (n := n)
  let xs := Walk.frame r (cons .zero x) d
  have s := Walk.source (Δ := H :: Γ) r (cons .zero x) d
  have p := MP.right s
  have q := Walk.depth (Δ := H :: Γ) r (cons .zero x) d
  have e := binaryComp .sub _ _ xs q p
  refine .impIntro (casesOf (zeroCases (.binary .sub d x)) ?_ ?_)
  · refine moveExpr ((Walk.Action.shiftTerm _ _).eqTrans ((Walk.shiftOpen _ _).eqTrans
      (takeZero _ Shift.variableP _ xs (PRA.under _ (MP.left s))
        (pairAt (.equation (.zero xs)) (takeZero _ _ _ xs
          ((PRA.under _ e).eqTrans (.logical (.premise .zero)))
          (unaryComp .succ _ xs (PRA.under _ p))))))) (variableOk (TreeScan.incBound (PRA.under _ lt)))
  · refine moveExpr ((Walk.Action.shiftTerm _ _).eqTrans ((Walk.shiftOpen _ _).eqTrans
      (takeZero _ Shift.variableP _ xs (PRA.under _ (MP.left s))
        (pairAt (.equation (.zero xs)) (takeSucc _ _ _ xs (i := .unary .pred (.binary .sub d x))
          ((PRA.under _ e).eqTrans (.logical (.premise .zero))) (PRA.under _ p))))))
      (variableOk (withinNext (PRA.under _ lt)))

def appTest (h : Proof Δ (expression w (cons .one x))) :
    Proof Δ (gets Expression.step Expression.application (cons .one x) w .one) := by
  let s := Expression.step
  let z := cons .one x
  have e : Proof Δ (gets s Expression.classify z w (.app Expression.application (env s z w))) :=
    takeSucc X (.zero 2) _ _ ((sourceAt _ _ _).eqTrans (nodeEq _ _))
      (branchSkip (i := 0) (j := 1) (by decide) _ (branchHit _ 1 (.refl _)))
  exact e.symmEq.eqTrans (classify _ _ h)

def appBound (a b x : Term n) : Proof Δ (lower (appCode a b x) (.unary .succ x)) :=
  TreeScan.extendBound (withinPrev (TreeScan.extendBound (withinPrev
    (rightBound .one (cons a (cons b x)))) (rightBound a (cons b x)))) (rightBound b x)

def appParts (h : Proof Δ (expression w (appCode a b x))) :
    Proof Δ (.conj (symbolOk a b) (argsOk w x a)) := by
  let s := Expression.step
  let z := appCode a b x
  let xs := env s z w
  have i := sourceAt (Δ := Δ) s z w
  have ar := MP.left (MP.right i)
  have c := MP.right (MP.right i)
  have r := prior (MP.right c) (depthAt s z w) (WidthScan.less w (appBound a b x))
  have u := (ensure c (appTest h)).conjRight
  have t := gateElim (binaryComp Symbol.valid _ _ xs (MP.left c) ar) (constantAt 1 xs) u
  exact .conjIntro t.conjLeft
    (gateElim (unaryComp .rightCode _ xs r) (unaryComp .succ _ xs ar) t.conjRight).conjLeft

def appCase (m d a b x : Term n) : Case m d (appCode a b x) termClaim := by
  intro Γ ih
  let z := appCode a b x
  let H := expression (room m d) z
  have h := appParts (Δ := H :: Γ) (w := room m d) (a := a) (b := b) (x := x)
    (.logical (.premise .zero))
  have r := (use (PRA.under H ih) (WidthScan.less d (appBound a b x))).conjRight.conjLeft
  have v := (r.impElim (liveEq h.conjRight.symmEq (.succNotZero a))).eqTrans h.conjRight
  have e := (Walk.Action.shiftTerm (Δ := H :: Γ) d z).eqTrans
    ((Walk.Action.application .shift a b x d).eqTrans (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (vectorEq _ _).symmEq))))
  exact .impIntro (moveExpr e (applicationOk h.conjLeft v))

end TimeTravelZF.Arithmetic.Certificate.Lifting
