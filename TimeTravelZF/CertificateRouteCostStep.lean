
import TimeTravelZF.CertificateRouteCost

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}


namespace Enumeration
open Plan Translation
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)

open TreeScan.Travel (cat drop catCons)
open TreeScan.Travel.Placement (joinLaw joinRules dropWidth)
variable {d i j l r : Term n}

open TreeScan (replaceBound diffLive incBound)
open TreeScan.Travel.Anchor (sizeLaw sizeRules)

open Bounds (inForm)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)
variable {C : Formula n}



open TreeScan (extendBound maxBounds larger)
open Script.Scan (scopeValue)

def costAdvance (ok : Proof Δ (inForm w x)) (t j d : Term n) :
    Proof Δ (.imp (inside t j x d w) (.imp (lower j (descend d))
      (lower (costOf x) (costOf (head (move x d w j)))))) := by
  refine classify x w _ ?_ ?_ ?_ ?_ ok
  · intro Γ a eq _
    have k := (mapTwo .add (.refl d) (mapOne Lists.size (mapOne entries eq))).eqTrans
      (finishAtom d a)
    refine .impIntro (.impIntro ?_)
    have h : Proof (lower j (descend d) :: inside t j x d w :: Γ)
        (inside t j x d w) := .logical (.premise (.succ .zero))
    exact .absurd (impossible (.logical (.premise .zero))
      (replaceBound (PRA.under _ (PRA.under _ k)) (.refl _) h.conjRight.conjRight.conjRight))
  · intro Γ a eq _
    refine .impIntro (.impIntro ?_)
    have lt : Proof (lower j (descend d) :: inside t j x d w :: Γ)
        (lower j (descend d)) := .logical (.premise .zero)
    have e := PRA.under (lower j (descend d)) (PRA.under (inside t j x d w) eq)
    exact replaceBound ((costMove e).eqTrans (costNeg a)).symmEq
      (cursorCost (moveNeg lt w e)).symmEq (withinNext (withinSelf _))
  · intro Γ a b eq _
    refine .impIntro (.impIntro ?_)
    have lt : Proof (lower j (descend d) :: inside t j x d w :: Γ)
        (lower j (descend d)) := .logical (.premise .zero)
    have e := PRA.under (lower j (descend d)) (PRA.under (inside t j x d w) eq)
    exact replaceBound ((costMove e).eqTrans (costPair a b)).symmEq
      (.refl _) (forkCost (movePair lt w e))
  · intro Γ a eq _
    refine .impIntro (.impIntro ?_)
    have lt : Proof (lower j (descend d) :: inside t j x d w :: Γ)
        (lower j (descend d)) := .logical (.premise .zero)
    have e := PRA.under (lower j (descend d)) (PRA.under (inside t j x d w) eq)
    exact replaceBound ((costMove e).eqTrans (costBind a)).symmEq
      (cursorCost (moveBind lt w e)).symmEq (withinSelf _)

def costStep (h : Proof Δ (inside t j x d w)) :
    Proof Δ (lower (costOf x) (costOf (head (move x d w j)))) := by
  refine casesOf (Internal.compare (.unary .succ d) j) ?_ ?_
  · have le : Proof (lower (.unary .succ d) j :: Δ) (lower (.unary .succ d) j) :=
      .logical (.premise .zero)
    exact replaceBound (.refl _) (cursorCost (lowFork le _ _)).symmEq (withinSelf _)
  · have lt : Proof (upper (.unary .succ d) j :: Δ) (upper (.unary .succ d) j) :=
      .logical (.premise .zero)
    exact (PRA.under _ ((costAdvance h.conjLeft t j d).impElim h)).impElim (strictly lt)

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
