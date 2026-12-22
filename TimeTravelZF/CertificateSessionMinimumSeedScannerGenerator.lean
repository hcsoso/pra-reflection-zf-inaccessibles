import TimeTravelZF.CertificateSessionMinimumSeedScannerLoop
import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditProjection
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

open ClaimCode.Path (vectorCons vectorNil vectorMove appMove)
open TreeScan.Travel (cat catCons catNil fst snd)
open Walk (Action)
variable {p t u r : Term n}

open TreeScan.Travel (snoc snocNil snocCons pair size)
namespace Cursor
open Template (Row pairMove)
variable {g₀ : Term n}

def baseInput := ready (.var (n := 6) 0) (.var 1) (.var 2) (.var 3) (.var 4)
def stepInput := next (.var (n := 8) 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0) (.var 1)
def init := firstRow (show Proof [baseInput] baseInput from .logical (.premise .zero))
def step := nextRow (show Proof [stepInput] stepInput from .logical (.premise .zero))
def params (w g₀ a b x m : Term n) : Fin 6 → Term n :=
  Fin.cases w (Fin.cases g₀ (Fin.cases a (Fin.cases b (slots x m))))
def build (w g₀ a b x m i : Term n) :=
  Term.app (.recNat init.programOf step.programOf) (Fin.cases i (params w g₀ a b x m))

theorem subBuild {l : Nat} (σ : Fin n → Term l) :
    (build w g₀ a b x m i).subst σ =
      build (w.subst σ) (g₀.subst σ) (a.subst σ) (b.subst σ) (x.subst σ) (m.subst σ) (i.subst σ) := by
  unfold build
  rw [Term.subst]
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (fun a => Fin.elim0 a))))))) j <;> rfl

theorem subGoal {l : Nat} (σ : Fin n → Term l) :
    (goal w a b x i).subst σ =
      goal (w.subst σ) (a.subst σ) (b.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [goal,start,call,RootCode.application,out,tree,body,pre,post,image,argv,Template.Unfold.mapped,arg,
    counted,cat,equals,appCode,cons,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero]

theorem subReady {l : Nat} (σ : Fin n → Term l) :
    (ready w g₀ a b x).subst σ =
      ready (w.subst σ) (g₀.subst σ) (a.subst σ) (b.subst σ) (x.subst σ) := by
  simp only [ready,envOk,expression,tree,appCode,cons,Formula.subst,
    Term.subst_binary,Term.subst_one]

theorem subState {l : Nat} (σ : Fin n → Term l) :
    (state i x).subst σ = state (i.subst σ) (x.subst σ) := by
  simp only [state,cat,pre,post,size,Formula.subst,Term.subst_binary,Term.subst_unary]

theorem subNext {l : Nat} (σ : Fin n → Term l) :
    (next w g₀ a b x m i p).subst σ =
      next (w.subst σ) (g₀.subst σ) (a.subst σ) (b.subst σ) (x.subst σ)
        (m.subst σ) (i.subst σ) (p.subst σ) := by
  simp only [next,subReady,subState,evidence,proofAt,index,atHead,post,call,RootCode.application,out,tree,
    WidthScan.key,WidthScan.reserve,pair,TreeScan.Travel.plus,Assembly.checked,seq,subGoal,equals,appCode,cons,
    size,lower,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one]

def base (m : Term n) (h : Proof Δ (ready w g₀ a b x)) :
    Proof Δ (Assembly.checked (build w g₀ a b x m .zero) w g₀ (goal w a b x .zero)) := by
  let σ := params w g₀ a b x m
  have v : Proof Δ (baseInput.subst σ) := by rw [baseInput,subReady]; exact h
  have c := init.runAt σ v
  simp only [subGoal,Term.subst_zero] at c
  exact (mapOne (course Base.proofStep) (Proof.equation (.recZero init.programOf step.programOf σ))).eqTrans c

def move (h : Proof Δ (next w g₀ a b x m i (build w g₀ a b x m i))) :
    Proof Δ (Assembly.checked (build w g₀ a b x m (.unary .succ i)) w g₀ (goal w a b x (.unary .succ i))) := by
  let σ := params w g₀ a b x m
  let ρ : Fin 8 → Term n := Fin.cases i (Fin.cases (build w g₀ a b x m i) σ)
  have v : Proof Δ (stepInput.subst ρ) := by rw [stepInput,subNext]; exact h
  have c := step.runAt ρ v
  simp only [subGoal,Term.subst_unary] at c
  exact (mapOne (course Base.proofStep) (Proof.equation (.recSucc init.programOf step.programOf σ i))).eqTrans c
end Cursor
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
