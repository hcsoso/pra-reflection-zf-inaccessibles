
import TimeTravelZF.CertificateRouteCostStep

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

def costLaw (t j u s i : Term n) :=
  Formula.imp (focus t j u) (.imp (active t j .zero s)
    (lower (costOf (head s)) (costOf (head (travel s j i)))))

def costLawZero (t j u s : Term n) : Proof Δ (costLaw t j u s .zero) :=
  .impIntro (.impIntro (replaceBound (.refl _) (costMove
    (mapOne tailP (travelZero s j))).symmEq (withinSelf _)))

def costLawSucc (t j u s i : Term n) :
    Proof Δ (.imp (costLaw t j u s i) (costLaw t j u s (.unary .succ i))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  let Γ := active t j .zero s :: focus t j u :: costLaw t j u s i :: Δ
  have h : Proof Γ (costLaw t j u s i) := .logical (.premise (.succ (.succ .zero)))
  have f : Proof Γ (focus t j u) := .logical (.premise (.succ .zero))
  have z : Proof Γ (active t j .zero s) := .logical (.premise .zero)
  have v := ((allSteps _ _ _ _ i).impElim f).impElim z
  exact extendBound ((h.impElim f).impElim z) (replaceBound (.refl _)
    (costMove (mapOne tailP (travelSucc s j i))).symmEq (costStep v.conjLeft))

def costTravel (t j u s i : Term n) : Proof Δ (costLaw t j u s i) := by
  let A := costLaw (rise t) (rise j) (rise u) (rise s) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.imp (activeFree _ _ _ _)
      (.eq _ _))) ?_ ?_
    · simp only [A,costLaw,costOf,focus,active,pace,inside,covers,finish,position,after,extent,plus,
      sizeOfList,catalogue,cat,drop,travel,flagAt,proofAt,head,rest,cons,lower,
      inForm,Bounds.valid,Bounds.fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      Term.subst,Fin.cases_zero,Formula.instantiate,dropRise]
      exact costLawZero _ _ _ _
    · simp only [A,costLaw,costOf,focus,active,pace,inside,covers,finish,position,after,extent,plus,
      sizeOfList,catalogue,cat,drop,travel,flagAt,proofAt,head,rest,cons,lower,
      inForm,Bounds.valid,Bounds.fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      Term.subst,Fin.cases_zero,atSuccessor,stepRise]
      exact costLawSucc _ _ _ _ _
  simpa only [A,costLaw,costOf,focus,active,pace,inside,covers,finish,position,after,extent,plus,
      sizeOfList,catalogue,cat,drop,travel,flagAt,proofAt,head,rest,cons,lower,
      inForm,Bounds.valid,Bounds.fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      Term.subst,Fin.cases_zero,Formula.instantiate,dropRise] using Proof.allElim i h


def costAtFocus (f : Proof Δ (focus (catalogue x) j u)) (ok : Proof Δ (inForm w x))
    (span : Proof Δ (covers j .zero x)) : Proof Δ (lower (costOf x) (costOf (rest u))) := by
  let s := frame x .zero w
  let t := catalogue x
  have start : Proof Δ (active t j .zero s) :=
    install (.refl _) (.conjIntro ok (.conjIntro (root x) span)) (.impIntro (withinSelf _))
  have h := ((allSteps _ _ _ _ (.unary .succ j)).impElim f).impElim start
  have eq := (arrive f ok span).conjLeft
  have v := mapTwo Lists.drop eq (.refl t)
  have q := (mapTwo .nodeCode (.refl u) (mapOne headP v.symmEq)).eqTrans (f.conjLeft.eqTrans v)
  have body := identify (.conjIntro q f.conjRight) h.conjLeft.conjRight.conjLeft
    (localPair h.conjLeft.conjLeft)
  exact replaceBound (costMove (readCursor _ _ _)) (costMove body.symmEq)
    (((costTravel _ _ _ _ (.unary .succ j)).impElim f).impElim start)

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
