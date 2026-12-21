import TimeTravelZF.CertificateInertRoute

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Inert
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth room normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}

open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

def varCase (sub : Bool) (m d x : Term n) : Case sub m d (cons .zero x) (termClaim sub) := by
  intro Γ _
  let H := expression d (cons .zero x)
  have h := Lifting.varBound (Δ := H :: Γ) (w := d) (x := x) (.logical (.premise .zero))
  cases sub
  · exact .impIntro (Recover.shiftLow h)
  · exact .impIntro (Instancing.substLow m h)

def appCase (sub : Bool) (m d a b x : Term n) : Case sub m d (appCode a b x) (termClaim sub) := by
  intro Γ ih
  let H := expression d (appCode a b x)
  have h := appParts (Δ := H :: Γ) (w := d) (a := a) (b := b) (x := x)
    (.logical (.premise .zero))
  have r := (use sub (PRA.under H ih) (WidthScan.less d (appBound a b x))).conjRight.conjLeft
  have v := r.impElim (liveEq h.conjRight.symmEq (.succNotZero a))
  exact .impIntro ((Walk.Action.application (op sub m) a b x d).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) v))))

def appNode (sub : Bool) (m d x : Term n) : Case sub m d (cons .one x) (termClaim sub) := by
  intro Γ ih
  let H := expression d (cons .one x)
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (change sub (u := .expr) (appShape ok) (PRA.under _ ih) ok (appCase sub _ _ _ _ _))

def termCase (sub : Bool) (m d x : Term n) : Case sub m d x (termClaim sub) :=
  dispatch sub Expression.valid .expr Expression.step termCases classify
    (fun _ _ => route sub 0 (varCase sub _ _ _) (route sub 1 (appNode sub _ _ _) (reject sub))) x

def listStep (sub : Bool) (m d x y : Term n) : Case sub m d (cons x y) (argsClaim sub) := by
  intro Γ ih
  let w := d
  let H := nonzeroTerm (count (cons x y) w)
  have h := liveEq (listEq (Δ := H :: Γ) x y w) (.logical (.premise .zero))
  have u := (use sub (PRA.under H ih) (WidthScan.less d (leftBound x y))).conjLeft.impElim (needOne h)
  have v := (use sub (PRA.under H ih) (WidthScan.less d (rightBound x y))).conjRight.conjLeft.impElim
    (listTail h)
  exact .impIntro ((Walk.Action.link (op sub m) d x y).eqTrans (mapTwo .nodeCode u v))

def listChange (sub : Bool) (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier sub (WidthScan.key x d) m))
    (r : Case sub m d y (argsClaim sub)) : Proof Δ ((argsClaim sub) m d x) := by
  let u := moveCount d e
  have ih := r (changeEarlier sub e h)
  exact .impIntro ((PRA.under _ (move sub .vector m e (.refl d))).eqTrans
    (((PRA.under _ ih).impElim (liveEq (PRA.under _ u) (.logical (.premise .zero)))).eqTrans
      (PRA.under _ e.symmEq)))

def listCase (sub : Bool) (m d x : Term n) : Case sub m d x (argsClaim sub) := by
  intro Γ ih
  refine TreeScan.Orient.split (.eq x .zero) ?_ ?_
  · refine listChange sub (.logical (.premise .zero)) (PRA.under _ ih) ?_
    intro Ω _
    exact .impIntro (Walk.Action.empty (op sub m) d)
  · have e := PairRange.nonempty (Δ := nonzeroTerm x :: Γ) (x := x) (.logical (.premise .zero))
    exact listChange sub e.symmEq (PRA.under _ ih) (listStep sub _ _ _ _)

end TimeTravelZF.Arithmetic.Certificate.Inert