import TimeTravelZF.CertificateRecoverVariable

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Recover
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

def instTerm (d : Term n) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Walk.Action.term (.inst fresh) d x) (Walk.Action.term (.inst fresh) d y)) :=
  mapOne .leftCode (mapThree (Substitution.scanWith Substitution.step) h (.refl d) (.refl fresh))

def instVector (d : Term n) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Walk.Action.vector (.inst fresh) d x) (Walk.Action.vector (.inst fresh) d y)) :=
  mapOne .rightCode (mapThree (Substitution.scanWith Substitution.step) h (.refl d) (.refl fresh))

def atRef (d x : Term n) : Proof Δ (.eq (transform .expr (ref x) d) (ref x)) := by
  refine casesOf (Internal.compare d x) ?_ ?_
  · have h : Proof (lower d x :: Δ) (lower d x) := assumeEq
    refine (instTerm d (shiftLow (TreeScan.incBound h))).eqTrans ?_
    refine casesOf (Internal.compare x d) ?_ ?_
    · have l : Proof (lower x d :: lower d x :: Δ) (lower x d) := assumeEq
      have e := mapTwo .nodeCode (.refl .zero) (bothSubZero (small (PRA.under _ h)) (small l))
      exact (instTerm d e).eqTrans ((substSame d).eqTrans e.symmEq)
    · exact substLow (PairRange.strictBound assumeEq)
  · have h : Proof (upper d x :: Δ) (lower x (.unary .succ d)) := PairRange.strictBound assumeEq
    exact (instTerm d (shiftHigh h)).eqTrans
      ((substHigh (TreeScan.incBound (withinPrev h))).eqTrans
        (mapTwo .nodeCode (.refl .zero) (predSucc x)))

def varCase (m d x : Term n) : Case m d (cons .zero x) termClaim := by
  intro Γ _
  exact .impIntro (atRef d x)

def appCase (m d a b x : Term n) : Case m d (appCode a b x) termClaim := by
  intro Γ ih
  let H := expression (room m d) (appCode a b x)
  have h := appParts (Δ := H :: Γ) (w := room m d) (a := a) (b := b) (x := x)
    (.logical (.premise .zero))
  have r := (use (PRA.under H ih) (WidthScan.less d (appBound a b x))).conjRight.conjLeft
  have v := r.impElim (liveEq h.conjRight.symmEq (.succNotZero a))
  exact .impIntro ((instTerm d (Walk.Action.application .shift a b x (.unary .succ d))).eqTrans
    ((Walk.Action.application (.inst fresh) a b _ d).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) v)))))

def appNode (m d x : Term n) : Case m d (cons .one x) termClaim := by
  intro Γ ih
  let H := expression (room m d) (cons .one x)
  have ok : Proof (H :: Γ) H := .logical (.premise .zero)
  exact .impIntro (change (u := .expr) (appShape ok) (PRA.under _ ih) ok (appCase _ _ _ _ _))

def termCase (m d x : Term n) : Case m d x termClaim :=
  dispatch Expression.valid .expr Expression.step termCases classify
    (fun _ _ => route 0 (varCase _ _ _) (route 1 (appNode _ _ _) reject)) x

def listStep (m d x y : Term n) : Case m d (cons x y) argsClaim := by
  intro Γ ih
  let w := room m d
  let H := nonzeroTerm (count (cons x y) w)
  have h := liveEq (listEq (Δ := H :: Γ) x y w) (.logical (.premise .zero))
  have u := (use (PRA.under H ih) (WidthScan.less d (leftBound x y))).conjLeft.impElim (needOne h)
  have v := (use (PRA.under H ih) (WidthScan.less d (rightBound x y))).conjRight.conjLeft.impElim
    (listTail h)
  exact .impIntro ((instVector d (Walk.Action.link .shift (.unary .succ d) x y)).eqTrans
    ((Walk.Action.link (.inst fresh) d _ _).eqTrans (mapTwo .nodeCode u v)))

def listChange (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m))
    (r : Case m d y argsClaim) : Proof Δ (argsClaim m d x) := by
  let u := moveCount (room m d) e
  have ih := r (changeEarlier e h)
  exact .impIntro ((PRA.under _ (move .vector e (.refl d))).eqTrans
    (((PRA.under _ ih).impElim (liveEq (PRA.under _ u) (.logical (.premise .zero)))).eqTrans
      (PRA.under _ e.symmEq)))

def listCase (m d x : Term n) : Case m d x argsClaim := by
  intro Γ ih
  refine TreeScan.Orient.split (.eq x .zero) ?_ ?_
  · refine listChange (.logical (.premise .zero)) (PRA.under _ ih) ?_
    intro Ω _
    exact .impIntro ((instVector d (Walk.Action.empty .shift (.unary .succ d))).eqTrans
      (Walk.Action.empty (.inst fresh) d))
  · have e := PairRange.nonempty (Δ := nonzeroTerm x :: Γ) (x := x) (.logical (.premise .zero))
    exact listChange e.symmEq (PRA.under _ ih) (listStep _ _ _ _)

end TimeTravelZF.Arithmetic.Certificate.Recover
