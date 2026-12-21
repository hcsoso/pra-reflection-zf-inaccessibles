import TimeTravelZF.CertificateExchangeVariable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Exchange
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
open Recover (Kind ref small pos shiftLow shiftHigh)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open Walk (Action)
set_option maxHeartbeats 1500000

open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

def varCase (m d x : Term n) : Case m d (cons .zero x) termClaim := by
  intro Γ ih
  exact .impIntro (PRA.under _ (atRef d x ih.conjLeft))

def appCase (m d a b x : Term n) : Case m d (appCode a b x) termClaim := by
  intro Γ ih
  let H := expression (scope m d) (appCode a b x)
  have h := appParts (Δ := H :: Γ) (w := scope m d) (a := a) (b := b) (x := x)
    (.logical (.premise .zero))
  have r := (use (PRA.under H ih) (WidthScan.less d (appBound a b x))).conjRight.conjLeft
  have v := r.impElim (liveEq h.conjRight.symmEq (.succNotZero a))
  exact .impIntro (meetBy .expr
    (Action.application (.inst (arg m)) a b x d) (Action.application .shift a b _ d)
    (Action.application .shift a b x (.unary .succ d)) (Action.application (.inst (up (arg m))) a b _ d)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) v))))

def appNode (m d x : Term n) : Case m d (cons .one x) termClaim := by
  intro Γ ih
  let H := expression (scope m d) (cons .one x)
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (change (u := .expr) (appShape ok) (PRA.under _ ih) ok (appCase _ _ _ _ _))

def termCase (m d x : Term n) : Case m d x termClaim :=
  dispatch Expression.valid .expr Expression.step termCases classify
    (fun _ _ => route 0 (varCase _ _ _) (route 1 (appNode _ _ _) reject)) x

def listStep (m d x y : Term n) : Case m d (cons x y) argsClaim := by
  intro Γ ih
  let w := scope m d
  let H := nonzeroTerm (count (cons x y) w)
  have h := liveEq (listEq (Δ := H :: Γ) x y w) (.logical (.premise .zero))
  have u := (use (PRA.under H ih) (WidthScan.less d (leftBound x y))).conjLeft.impElim (needOne h)
  have v := (use (PRA.under H ih) (WidthScan.less d (rightBound x y))).conjRight.conjLeft.impElim
    (listTail h)
  exact .impIntro (meetBy .vector
    (Action.link (.inst (arg m)) d x y) (Action.link .shift d _ _)
    (Action.link .shift (.unary .succ d) x y) (Action.link (.inst (up (arg m))) d _ _)
    (mapTwo .nodeCode u v))

def listChange (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m))
    (r : Case m d y argsClaim) : Proof Δ (argsClaim m d x) := by
  let u := moveCount (scope m d) e
  have ih := r (changeEarlier e h)
  exact .impIntro (move .vector (PRA.under _ e.symmEq) (.refl d)
    ((PRA.under _ ih).impElim (liveEq (PRA.under _ u) (.logical (.premise .zero)))))

def listCase (m d x : Term n) : Case m d x argsClaim := by
  intro Γ ih
  refine TreeScan.Orient.split (.eq x .zero) ?_ ?_
  · refine listChange (.logical (.premise .zero)) (PRA.under _ ih) ?_
    intro Ω _
    exact .impIntro (meet .vector
      (Action.empty (.inst (arg m)) d) (Action.empty .shift d)
      (Action.empty .shift (.unary .succ d)) (Action.empty (.inst (up (arg m))) d))
  · have e := PairRange.nonempty (Δ := nonzeroTerm x :: Γ) (x := x) (.logical (.premise .zero))
    exact listChange e.symmEq (PRA.under _ ih) (listStep _ _ _ _)


end TimeTravelZF.Arithmetic.Certificate.Exchange
