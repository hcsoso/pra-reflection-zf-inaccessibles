import TimeTravelZF.CertificateInstanceRoute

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
open Lifting (listEq listTail listSucc moveCount)

def listStep (m d x y : Term n) : Case m d (cons x y) argsClaim := by
  intro Γ ih
  let w := origin m d
  let H := nonzeroTerm (count (cons x y) w)
  have h := liveEq (listEq (Δ := H :: Γ) x y w) (.logical (.premise .zero))
  have l := needOne h
  have r := listTail h
  have u := ((use (PRA.under H ih) (WidthScan.less d (leftBound x y))).conjLeft).impElim l
  have v := ((use (PRA.under H ih) (WidthScan.less d (rightBound x y))).conjRight.conjLeft).impElim r
  have e := mapOne .rightCode (mapTwo (scan Expression.step)
    (Walk.Action.link (Δ := H :: Γ) (.inst (snd m)) d x y) (.refl (target m d)))
  exact .impIntro (e.eqTrans ((listSucc u (liveEq v.symmEq r)).eqTrans
    ((mapOne .succ v).eqTrans (listSucc l r).symmEq)))

def moveCount (w : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (count x w) (count y w)) :=
  mapOne .rightCode (mapTwo (scan Expression.step) e (.refl _))

def listChange (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m))
    (r : Case m d y argsClaim) : Proof Δ (argsClaim m d x) := by
  let u := moveCount (origin m d) e
  let v := moveCount (target m d) (move m .vector e (.refl d))
  have ih := r (changeEarlier e h)
  exact .impIntro ((PRA.under _ v).eqTrans (((PRA.under _ ih).impElim
    (liveEq (PRA.under _ u) (.logical (.premise .zero)))).eqTrans (PRA.under _ u.symmEq)))

def listCase (m d x : Term n) : Case m d x argsClaim := by
  intro Γ ih
  refine TreeScan.Orient.split (.eq x .zero) ?_ ?_
  · refine listChange (.logical (.premise .zero)) (PRA.under _ ih) ?_
    intro Ω _
    have e := Walk.Action.empty (Δ := Ω) (.inst (snd m)) d
    have v := (moveCount (target m d) e).eqTrans
      ((nilArgs _).eqTrans (nilArgs (origin m d)).symmEq)
    exact .impIntro (PRA.under _ v)
  · have e := PairRange.nonempty (Δ := nonzeroTerm x :: Γ) (x := x) (.logical (.premise .zero))
    exact listChange e.symmEq (PRA.under _ ih) (listStep _ _ _ _)

end TimeTravelZF.Arithmetic.Certificate.Instancing
