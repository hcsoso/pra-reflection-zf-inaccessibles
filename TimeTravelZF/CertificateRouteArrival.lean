import TimeTravelZF.CertificateRouteTravel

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



open Script.Scan (scopeValue)
def allSteps (t j u s i : Term n) : Proof Δ (law t j u s i) := by
  let A := law (rise t) (rise j) (rise u) (rise s) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.eq _ _)) (.imp (activeFree _ _ _ _)
      (activeFree _ _ _ _))) ?_ ?_
    · simp only [A,law,focus,active,pace,inside,covers,finish,position,after,extent,plus,
      sizeOfList,catalogue,cat,drop,travel,flagAt,proofAt,head,rest,cons,lower,
      inForm,Bounds.valid,Bounds.fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      Term.subst,Fin.cases_zero,Formula.instantiate,dropRise]
      exact lawZero _ _ _ _
    · simp only [A,law,focus,active,pace,inside,covers,finish,position,after,extent,plus,
      sizeOfList,catalogue,cat,drop,travel,flagAt,proofAt,head,rest,cons,lower,
      inForm,Bounds.valid,Bounds.fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      Term.subst,Fin.cases_zero,atSuccessor,stepRise]
      exact lawSucc _ _ _ _ _
  simpa only [A,law,focus,active,pace,inside,covers,finish,position,after,extent,plus,
      sizeOfList,catalogue,cat,drop,travel,flagAt,proofAt,head,rest,cons,lower,
      inForm,Bounds.valid,Bounds.fitsWidth,scopeValue,nonzeroTerm,Formula.neg,Formula.subst,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
      Term.subst,Fin.cases_zero,Formula.instantiate,dropRise] using Proof.allElim i h

def endState (x w j : Term n) :=
  travel (frame x .zero w) j (.unary .succ j)

def arrival (x w j : Term n) := proofAt (endState x w j)
def occurrence (x w j u : Term n) :=
  let d := arrival x w j
  Formula.conj (.eq j (.unary .succ d))
    (.conj (position (catalogue x) d (rest u))
      (inForm (flagAt (endState x w j)) (rest u)))

def arrive (f : Proof Δ (focus (catalogue x) j u)) (ok : Proof Δ (inForm w x))
    (span : Proof Δ (covers j .zero x)) : Proof Δ (occurrence x w j u) := by
  let s := frame x .zero w
  let t := catalogue x
  have start : Proof Δ (active t j .zero s) :=
    install (.refl _) (.conjIntro ok (.conjIntro (root x) span)) (.impIntro (withinSelf _))
  have h := ((allSteps _ _ _ _ (.unary .succ j)).impElim f).impElim start
  have eq : Proof Δ (.eq j (.unary .succ (arrival x w j))) := by
    refine TreeScan.Orient.split (.eq j (.unary .succ (arrival x w j)))
      (.logical (.premise .zero)) ?_
    exact .absurd (impossible (PRA.under _ h.conjLeft.conjRight.conjRight.conjLeft)
      ((PRA.under _ h.conjRight).impElim (.logical (.premise .zero))))
  have v := mapTwo Lists.drop eq (.refl t)
  have q := (mapTwo .nodeCode (.refl u) (mapOne headP v.symmEq)).eqTrans (f.conjLeft.eqTrans v)
  have pos := h.conjLeft.conjRight.conjLeft
  have valid := h.conjLeft.conjLeft
  have body := identify (.conjIntro q f.conjRight) pos (localPair valid)
  exact .conjIntro eq (.conjIntro (positionMove body.symmEq (.refl _) pos)
    (Bounds.transport (mapOne formulaArity body.symmEq) valid))

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode