import TimeTravelZF.CertificateSessionMinimumSeedScannerTerms
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

def listStep (m d x y : Term n) : Case m d (cons x y) lists := by
  intro Γ ih
  let H := nonzeroTerm (count (cons x y) d)
  have h := liveEq (listEq (Δ := H :: Γ) x y d) (.logical (.premise .zero))
  have l := needOne h
  have r := listTail h
  have u := (use (PRA.under H ih) (WidthScan.less d (leftBound x y))).conjLeft.impElim l
  have v := (use (PRA.under H ih) (WidthScan.less d (rightBound x y))).conjRight.impElim r
  have pos := (zeroCases _).impElim r
  have s := Fuel.consVector u (v.eqTrans pos)
  have e := mapOne .rightCode (mapTwo (scan Symbol.step) (child (Δ := H :: Γ) x y) (.refl d))
  exact .impIntro (e.eqTrans (s.eqTrans ((mapOne .succ pos.symmEq).eqTrans (Lifting.listSucc l r).symmEq)))

def listChange (e : Proof Δ (.eq x y)) (h : Proof Δ (earlier (WidthScan.key x d) m))
    (r : Case m d y lists) : Proof Δ (lists d x) := by
  let u := moveCount d e
  have ih := r (changeEarlier e h)
  exact .impIntro ((PRA.under _ (seqMove e (.refl d))).eqTrans
    (((PRA.under _ ih).impElim (liveEq (PRA.under _ u) (.logical (.premise .zero)))).eqTrans
      (PRA.under _ u.symmEq)))

def listCase (m d x : Term n) : Case m d x lists := by
  intro Γ ih
  refine TreeScan.Orient.split (.eq x .zero) ?_ ?_
  · refine listChange (.logical (.premise .zero)) (PRA.under _ ih) ?_
    intro Ω _
    have e := mapOne .rightCode (mapTwo (scan Symbol.step) (empty (n := n) (Δ := Ω)) (.refl d))
    exact .impIntro (PRA.under _ (e.eqTrans ((Fuel.nilVector d).eqTrans (nilArgs d).symmEq)))
  · have e := PairRange.nonempty (Δ := nonzeroTerm x :: Γ) (x := x) (.logical (.premise .zero))
    exact listChange e.symmEq (PRA.under _ ih) (listStep _ _ _ _)

def localClaim : Local := fun {_} m d x {_} h => .conjIntro (termCase m d x h) (listCase m d x h)

def valid (h : Proof Δ (expression w x)) : Proof Δ (symbolOk w (.unary compiler x)) :=
  (atKey (x := x) (d := w) (Prefix.run test (prefixStep localClaim) _ .zero)).conjLeft.impElim h

end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
