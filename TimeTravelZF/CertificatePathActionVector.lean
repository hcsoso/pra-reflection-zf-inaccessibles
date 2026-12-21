import TimeTravelZF.CertificatePathActionTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion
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


open Recover (ref)
open Walk (Action)
open TreeScan (incBound withinFromSub extendBound)
open Lifting (appShape appParts appBound termCases classify listEq listTail moveCount ensure flagLive)
variable {t j : Term n} {bck : Bool}

variable {p : Params n}

def listStepCase (bck : Bool) (p : Params n) (x y : Term n) :
    Case bck p (cons x y) argsClaim := by
  intro Γ ih
  let H := nonzeroTerm (count (cons x y) p.w)
  have h := liveEq (listEq (Δ := H :: Γ) x y p.w) (.logical (.premise .zero))
  have u := (ih.all (Γ := H :: Γ) (fun z => PRA.under _ z) (leftBound x y)).conjLeft.impElim (needOne h)
  have v := (ih.all (Γ := H :: Γ) (fun z => PRA.under _ z) (rightBound x y)).conjRight.impElim
    (listTail h)
  exact .impIntro ((vectorMove (op bck p) p.j (vectorCons _ _ _)).eqTrans
    ((Action.link _ _ _ _).eqTrans ((mapTwo .nodeCode u v).eqTrans (vectorCons _ _ _).symmEq)))

def listChange (e : Proof Δ (.eq x y)) (h : Earlier Δ bck p x)
    (r : Case bck p y argsClaim) : Proof Δ (argsClaim bck p x) := by
  let u := moveCount p.w e
  have ih := r (changeEarlier e h)
  exact .impIntro ((vectorMove (op bck p) p.j (mapTwo listLift (.refl _) (PRA.under _ e))).eqTrans
    (((PRA.under _ ih).impElim (liveEq (PRA.under _ u) (.logical (.premise .zero)))).eqTrans
      (mapTwo listLift (.refl _) (PRA.under _ e.symmEq))))

def listCase (bck : Bool) (p : Params n) (x : Term n) : Case bck p x argsClaim := by
  intro Γ ih
  refine TreeScan.Orient.split (.eq x .zero) ?_ ?_
  · refine listChange (.logical (.premise .zero)) (ih.push _) ?_
    intro Ω _
    exact .impIntro ((vectorMove (op bck p) p.j (vectorNil _)).eqTrans
      ((Action.empty _ _).eqTrans (vectorNil _).symmEq))
  · have e := PairRange.nonempty (Δ := nonzeroTerm x :: Γ) (x := x) (.logical (.premise .zero))
    exact listChange e.symmEq (ih.push _) (listStepCase _ _ _ _)

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path.Fusion