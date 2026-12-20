import TimeTravelZF.CertificateLiftRoute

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

open Script.Scan (requireOne passOne passLive)

def termRead (x w : Term n) :
    Proof Δ (.eq (classified Expression.step x w) (.binary Expression.valid x w)) :=
  (unaryComp .leftCode _ (slots x w) (.refl (.binary (scan Expression.step) x w))).symmEq

def listBody (x y w : Term n) :=
  requireOne (.binary Expression.valid x w)
    (.ternary .ifZero (count y w) .zero (.unary .succ (count y w)))

def listEq (x y w : Term n) : Proof Δ (.eq (count (cons x y) w) (listBody x y w)) := by
  let z := cons x y
  let s := Expression.step
  let xs := env s z w
  have i := sourceAt (Δ := Δ) s z w
  have d := depthAt (Δ := Δ) s z w
  have l := prior (MP.left i) d (WidthScan.less w (leftBound x y))
  have r := prior (MP.right i) d (WidthScan.less w (rightBound x y))
  have e := (unaryComp .leftCode _ xs l).eqTrans (termRead x w)
  have h := unaryComp .rightCode _ xs r
  refine lastAt Expression.classify (k := Symbol.listCheck) ?_
  refine takeSucc X (constNat 2 1) _ xs (i.eqTrans (nodeEq _ _)) ?_
  refine (gateEquation _ _ _ xs e (constantAt 1 xs)).eqTrans ?_
  have u := ternaryComp .ifZero _ (.zero 2) _ xs h (.equation (.zero xs)) (unaryComp .succ _ xs h)
  exact mapThree .ifZero (.refl _) (mapThree .ifZero (.refl _) u (.refl _)) (.refl _)

def listTail (h : Proof Δ (nonzeroTerm (listBody x y w))) :
    Proof Δ (nonzeroTerm (count y w)) :=
  needLive (liveEq (passOne (needOne h)) h)

def listSucc (l : Proof Δ (expression w x)) (r : Proof Δ (nonzeroTerm (count y w))) :
    Proof Δ (.eq (count (cons x y) w) (.unary .succ (count y w))) :=
  (listEq _ _ _).eqTrans ((passOne l).eqTrans (passLive r))

def vectorEq (x d : Term n) :
    Proof Δ (.eq (upArgs x d) (Walk.Action.vector .shift d x)) :=
  unaryComp .rightCode _ (slots x d) (.refl _)

def vectorCons (x y d : Term n) :
    Proof Δ (.eq (upArgs (cons x y) d) (cons (upTerm x d) (upArgs y d))) :=
  (vectorEq _ _).eqTrans ((Walk.Action.link .shift d x y).eqTrans
    (mapTwo .nodeCode (Walk.Action.shiftTerm _ _).symmEq (vectorEq _ _).symmEq))

def listStep (m d x y : Term n) : Case m d (cons x y) argsClaim := by
  intro Γ ih
  let w := room m d
  let H := nonzeroTerm (count (cons x y) w)
  have h := liveEq (listEq (Δ := H :: Γ) x y w) (.logical (.premise .zero))
  have l := needOne h
  have r := listTail h
  have u := ((use (PRA.under H ih) (WidthScan.less d (leftBound x y))).conjLeft).impElim l
  have v := ((use (PRA.under H ih) (WidthScan.less d (rightBound x y))).conjRight.conjLeft).impElim r
  have e := mapOne .rightCode (mapTwo (scan Expression.step)
    (vectorCons (Δ := H :: Γ) x y d) (.refl (.unary .succ w)))
  exact .impIntro (e.eqTrans ((listSucc u (liveEq v.symmEq r)).eqTrans
    ((mapOne .succ v).eqTrans (listSucc l r).symmEq)))

def moveCount (w : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (count x w) (count y w)) :=
  mapOne .rightCode (mapTwo (scan Expression.step) e (.refl _))

def listChange (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m))
    (r : Case m d y argsClaim) : Proof Δ (argsClaim m d x) := by
  let u := moveCount (room m d) e
  let v := moveCount (.unary .succ (room m d)) (mapTwo Shift.argsP e (.refl d))
  have ih := r (changeEarlier e h)
  exact .impIntro ((PRA.under _ v).eqTrans (((PRA.under _ ih).impElim
    (liveEq (PRA.under _ u) (.logical (.premise .zero)))).eqTrans (PRA.under _ u.symmEq)))

def listCase (m d x : Term n) : Case m d x argsClaim := by
  intro Γ ih
  refine TreeScan.Orient.split (.eq x .zero) ?_ ?_
  · refine listChange (.logical (.premise .zero)) (PRA.under _ ih) ?_
    intro Ω _
    have e := (vectorEq (Δ := Ω) .zero d).eqTrans (Walk.Action.empty .shift d)
    have v := (moveCount (.unary .succ (room m d)) e).eqTrans
      ((nilArgs _).eqTrans (nilArgs (room m d)).symmEq)
    exact .impIntro (PRA.under _ v)
  · have e := PairRange.nonempty (Δ := nonzeroTerm x :: Γ) (x := x) (.logical (.premise .zero))
    exact listChange e.symmEq (PRA.under _ ih) (listStep _ _ _ _)

end TimeTravelZF.Arithmetic.Certificate.Lifting
