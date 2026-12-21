import TimeTravelZF.CertificateRouteInside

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



def advanceLaw (t j i x d w : Term n) :=
  Formula.imp (inside t j x d w) (.imp (lower j (descend d)) (.imp (lower d i)
    (active t j (.unary .succ i) (move x d w j))))

def proveAdvance (ok : Proof Δ (inForm w x)) (t j i d : Term n) :
    Proof Δ (advanceLaw t j i x d w) := by
  refine classify x w _ ?_ ?_ ?_ ?_ ok
  · intro Γ a eq _
    have k := (mapTwo .add (.refl d) (mapOne Lists.size (mapOne entries eq))).eqTrans
      (finishAtom d a)
    refine .impIntro (.impIntro (.impIntro ?_))
    have h : Proof (lower d i :: lower j (descend d) :: inside t j x d w :: Γ)
        (inside t j x d w) := .logical (.premise (.succ (.succ .zero)))
    exact .absurd (impossible (.logical (.premise (.succ .zero)))
      (replaceBound (PRA.under _ (PRA.under _ (PRA.under _ k))) (.refl _)
        h.conjRight.conjRight.conjRight))
  · intro Γ a eq _
    refine .impIntro (.impIntro (.impIntro ?_))
    let Ξ := lower d i :: lower j (descend d) :: inside t j x d w :: Γ
    have h : Proof Ξ (inside t j x d w) := .logical (.premise (.succ (.succ .zero)))
    have lt : Proof Ξ (lower j (descend d)) := .logical (.premise (.succ .zero))
    have p : Proof Ξ (lower d i) := .logical (.premise .zero)
    have e := PRA.under (lower d i) (PRA.under (lower j (descend d)) (PRA.under (inside t j x d w) eq))
    have v := insideMove e (.refl _) (.refl _) h
    have valid := Bounds.transport (Bounds.negativeArity a) v.conjLeft
    exact install (moveNeg lt w e)
      (passUnary v.conjRight.conjLeft v.conjRight.conjRight lt valid (negative a))
      (grew p j)
  · intro Γ a b eq _
    refine .impIntro (.impIntro (.impIntro ?_))
    let Ξ := lower d i :: lower j (descend d) :: inside t j x d w :: Γ
    have h : Proof Ξ (inside t j x d w) := .logical (.premise (.succ (.succ .zero)))
    have lt : Proof Ξ (lower j (descend d)) := .logical (.premise (.succ .zero))
    have p : Proof Ξ (lower d i) := .logical (.premise .zero)
    have e := PRA.under (lower d i) (PRA.under (lower j (descend d)) (PRA.under (inside t j x d w) eq))
    have v := insideMove e (.refl _) (.refl _) h
    exact pairStep v lt p (movePair lt w e)
  · intro Γ a eq _
    refine .impIntro (.impIntro (.impIntro ?_))
    let Ξ := lower d i :: lower j (descend d) :: inside t j x d w :: Γ
    have h : Proof Ξ (inside t j x d w) := .logical (.premise (.succ (.succ .zero)))
    have lt : Proof Ξ (lower j (descend d)) := .logical (.premise (.succ .zero))
    have p : Proof Ξ (lower d i) := .logical (.premise .zero)
    have e := PRA.under (lower d i) (PRA.under (lower j (descend d)) (PRA.under (inside t j x d w) eq))
    have v := insideMove e (.refl _) (.refl _) h
    have valid := Bounds.childBound v.conjLeft
    exact install (moveBind lt w e)
      (passUnary v.conjRight.conjLeft v.conjRight.conjRight lt valid (binder a))
      (grew p j)

def preserve (f : Proof Δ (focus t j u)) (h : Proof Δ (inside t j x d w))
    (p : Proof Δ (pace i j d)) :
    Proof Δ (active t j (.unary .succ i) (move x d w j)) := by
  refine TreeScan.Orient.split (.eq j (.unary .succ d)) ?_ ?_
  · have eq : Proof (.eq j (.unary .succ d) :: Δ) (.eq j (.unary .succ d)) := .logical (.premise .zero)
    have le := replaceBound (.refl _) eq.symmEq (withinSelf _)
    exact install (lowFork le _ _) (PRA.under _ h)
      (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ eq))))
  · have ne : Proof ((Formula.eq j (.unary .succ d)).neg :: Δ)
        (Formula.eq j (.unary .succ d)).neg := .logical (.premise .zero)
    have lt := passPair (PRA.under _ f) (PRA.under _ h.conjRight.conjLeft)
      (PRA.under _ h.conjRight.conjRight) (localPair (PRA.under _ h.conjLeft)) ne
    exact (((PRA.under _ (proveAdvance h.conjLeft t j i d)).impElim
      (PRA.under _ h)).impElim lt).impElim ((PRA.under _ p).impElim ne)

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode