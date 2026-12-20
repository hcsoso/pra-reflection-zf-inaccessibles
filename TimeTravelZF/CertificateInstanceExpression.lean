import TimeTravelZF.CertificateInstanceRaise

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Instancing
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (count)

open TreeScan.Travel (fst snd pair)
open Lifting (ensure flagLive)

open Lifting (varBound appParts appBound appShape classify termCases)
open Recover (ref small)

def variableAt (h : Proof Δ (usable m)) (lt : Proof Δ (lower (origin m d) (.unary .succ x))) :
    Proof Δ (expression (target m d) (transform m .expr (ref x) d)) := by
  refine casesOf (Internal.compare d x) ?_ ?_
  · have a : Proof (lower d x :: Δ) (lower d x) := assumeEq
    refine casesOf (Internal.compare x d) ?_ ?_
    · have b : Proof (lower x d :: lower d x :: Δ) (lower x d) := assumeEq
      have e := mapTwo .nodeCode (.refl .zero) (bothSubZero (small (PRA.under _ a)) (small b))
      have same := (move m .expr e (.refl d)).eqTrans (substSame (snd m) d)
      exact moveExpr same (raiseOk (snd m) d (PRA.under _ (PRA.under _ h)))
    · have below : Proof (upper x d :: lower d x :: Δ) (lower d (.unary .succ x)) :=
        PairRange.strictBound assumeEq
      exact moveExpr (substLow (snd m) below)
        (variableOk (TreeScan.extendBound (TreeScan.fitOfGap (addComm d (fst m))) below))
  · have above : Proof (upper d x :: Δ) (lower x (.unary .succ d)) := PairRange.strictBound assumeEq
    have pos := TreeScan.positiveOf (TreeScan.extendBound above (TreeScan.incBound (TreeScan.fitOfGap (zeroAdd d))))
    have eq := (zeroCases x).impElim pos
    exact moveExpr (substHigh (snd m) above)
      (variableOk (TreeScan.replaceBound (.refl _) eq (TreeScan.Inst.strip (PRA.under _ lt))))

def varCase (m d x : Term n) : Case m d (cons .zero x) termClaim := by
  intro Γ ih
  exact .impIntro (variableAt (PRA.under _ ih.conjLeft) (varBound (.logical (.premise .zero))))

def appCase (m d a b x : Term n) : Case m d (appCode a b x) termClaim := by
  intro Γ ih
  let z := appCode a b x
  let H := expression (origin m d) z
  have h := appParts (Δ := H :: Γ) (w := origin m d) (a := a) (b := b) (x := x)
    (.logical (.premise .zero))
  have r := (use (PRA.under H ih) (WidthScan.less d (appBound a b x))).conjRight.conjLeft
  have v := (r.impElim (liveEq h.conjRight.symmEq (.succNotZero a))).eqTrans h.conjRight
  exact .impIntro (moveExpr (Walk.Action.application (.inst (snd m)) a b x d) (applicationOk h.conjLeft v))

def appNode (m d x : Term n) : Case m d (cons .one x) termClaim := by
  intro Γ ih
  let H := expression (origin m d) (cons .one x)
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (change (u := .expr) (appShape ok) (PRA.under _ ih) ok (appCase _ _ _ _ _))

def termCase (m d x : Term n) : Case m d x termClaim :=
  dispatch Expression.valid .expr Expression.step termCases classify
    (fun _ _ => route 0 (varCase _ _ _) (route 1 (appNode _ _ _) reject)) x

end TimeTravelZF.Arithmetic.Certificate.Instancing
