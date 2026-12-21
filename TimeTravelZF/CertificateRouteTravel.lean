import TimeTravelZF.CertificateRouteAdvance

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



def activeMove (v : Proof Δ (.eq s r)) (h : Proof Δ (active t j i s)) :
    Proof Δ (active t j i r) :=
  .conjIntro (insideMove (mapOne tailP v) (mapOne tailP (mapOne headP v))
    (mapOne headP (mapOne headP v)) h.conjLeft) (paceMove (mapOne tailP (mapOne headP v)) h.conjRight)

def stepTerm (s j : Term n) := move (head s) (proofAt s) (flagAt s) j
def algorithm := TreeScan.Travel.Inputs.Test.term
  (stepTerm (.var (n := 2) 0) (.var 1))

theorem subStep (s j : Term n) :
    (stepTerm (.var (n := 2) 0) (.var 1)).subst (slots s j) = stepTerm s j := by
  simp only [stepTerm,move,childAt,chooseChild,diff,finish,plus,extent,sizeOfList,catalogue,
    frame,Plan.pack,cons,fork,descend,head,rest,proofAt,flagAt,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_one,numberSubst,Term.subst,slots,Fin.cases_zero]
  rfl

def algorithmEq (s j : Term n) : Proof Δ (.eq (.binary algorithm s j) (stepTerm s j)) := by
  have h := TreeScan.Travel.Inputs.Test.termEq (Δ := Δ) (slots s j)
    (stepTerm (.var 0) (.var 1))
  rw [subStep] at h
  exact h

def beginCode := Scan.MP.lhs (.proj 0 : Program 1)
def repeatCode := algorithm.apply₂ (.proj 1 : Program 3) (Scan.MP.rhs (.proj 2))
def travel (s j i : Term n) := Term.binary (Program.recNat beginCode repeatCode) i (cons s j)

def travelZero (s j : Term n) : Proof Δ (.eq (travel s j .zero) s) := by
  let σ : Fin 1 → Term n := Fin.cases (cons s j) Fin.elim0
  have h : Proof Δ (.eq (.app (.proj 0) σ) (cons s j)) := .equation (.proj 0 σ)
  exact (recBase _ beginCode repeatCode).eqTrans (MP.left h)

def travelSucc (s j i : Term n) :
    Proof Δ (.eq (travel s j (.unary .succ i)) (stepTerm (travel s j i) j)) := by
  let σ : Fin 3 → Term n := Fin.cases i (slots (travel s j i) (cons s j))
  have r : Proof Δ (.eq (.app (.proj 1) σ) (travel s j i)) := .equation (.proj 1 σ)
  have h : Proof Δ (.eq (.app (.proj 2) σ) (cons s j)) := .equation (.proj 2 σ)
  exact (recStep i _ beginCode repeatCode).eqTrans
    ((binaryComp algorithm _ _ σ r (MP.right h)).eqTrans (algorithmEq _ _))

def law (t j u s i : Term n) :=
  Formula.imp (focus t j u) (.imp (active t j .zero s) (active t j i (travel s j i)))

theorem activeFree (t j i s : Term n) : QuantifierFree (active t j i s) :=
  .conj (.conj (.imp (.eq _ _) .falsum) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.imp (.imp (.eq _ _) .falsum) (.eq _ _))

def lawZero (t j u s : Term n) : Proof Δ (law t j u s .zero) :=
  .impIntro (.impIntro (activeMove (travelZero s j).symmEq (.logical (.premise .zero))))

def lawSucc (t j u s i : Term n) :
    Proof Δ (.imp (law t j u s i) (law t j u s (.unary .succ i))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  let Γ := active t j .zero s :: focus t j u :: law t j u s i :: Δ
  have h : Proof Γ (law t j u s i) := .logical (.premise (.succ (.succ .zero)))
  have f : Proof Γ (focus t j u) := .logical (.premise (.succ .zero))
  have v := (h.impElim f).impElim (.logical (.premise .zero))
  exact activeMove (travelSucc s j i).symmEq (preserve f v.conjLeft v.conjRight)

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode