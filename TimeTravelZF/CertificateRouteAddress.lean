import TimeTravelZF.CertificateRoutePacked

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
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

namespace Service
open Maximal (existsCode)
open Template (Ambient)
open TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)
open Lifting (ensure open2 open5 ltL ltR)
variable {d k : Term n} {trial : Bool}

open Template.Standard (Fits Admissible)
open Pattern (Slots index)
open Walk (shiftVar substVar raised)
open Parameter (Slot Procedure ArithmeticRow InductionRow)


open Compiler.Layout (localInputs)
variable {m : Nat} {σ : Slots n m}

def valuesOk (v : Admissible Δ σ w) (i : Fin m) (x : Term n) :
    Admissible Δ (values (fun j => σ j i) x) (.unary .succ (.unary .succ w)) := by
  constructor
  · intro d l
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) l
    · change Proof Δ (expression (Pattern.width _ d) (σ (2+d) i))
      rw [Nat.add_comm]
      exact v.up.up.valid d i.succ.succ
    · change Proof Δ (expression (Pattern.width _ d) (Walk.var (1+d)))
      rw [Nat.add_comm]
      exact v.up.up.valid d (0 : Fin (m+1)).succ
    · exact SourceProgram.valueOk _ _
  · constructor
    · intro d j le l
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) l
      · exact v.stable.shift (2+d) j (by omega) i
      · have h := shiftVar (Δ := Δ) (1+d) j
        rw [ite_eq_right (by omega : ¬1+d < j)] at h
        exact h
      · exact fixedSource _ _ _
    · intro d j le l t
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) l
      · exact v.stable.subst (2+d) j (by omega) i t
      · have h := substVar (Δ := Δ) (1+(d+1)) j t
        rw [ite_eq_right (by omega : ¬1+(d+1) < j),ite_eq_left (by omega : j < 1+(d+1)),
          show 1+(d+1)-1 = 1+d by omega] at h
        exact h
      · exact fixedSource _ _ _

namespace Site
variable {B : Compiler.Layout} {S : Site B}
structure Address (S : Site B) (slot : Slot 2) where
  value : Nat → Term 2
  good : slot.Good localInputs
  agrees : ∀ d, Proof localInputs (.eq (raised d (T B)) (value d))
  valid : Admissible localInputs (values value body) (layer B)

def atTerm (S : Site B) (s : Slot 2) (ok : s.Good Uniform.hypotheses)
    (σ : Slots 2 m) (v : Admissible localInputs (Pattern.replace ρ σ) (W B))
    (t : Term m) (eq : B.argument = s.expr (σ 0) t) : S.Address (relocate s) := by
  let τ := Pattern.replace ρ σ
  let u := relocate s
  let z := fun d => u.expr (τ d) t
  refine ⟨z,good ok,?_,?_⟩
  · intro d
    have h : T B = u.expr (τ 0) t := by
      change B.argument.subst ρ = _
      rw [eq,subExpr]
      rfl
    rw [h]
    exact u.raiseExpr v.stable d t
  · exact valuesOk (u.plugOk (good ok) v (fun _ : Fin 1 => t)) 0 body

variable {slot : Slot 2}

def Address.compatible (a : S.Address slot) (bound : Slot.formulaPeak ClaimCode.shape < slot.arity) :
    S.fact (slot.form (values a.value body) ClaimCode.shape) :=
  S.getCompatible a.agrees bound

def Address.agreement (a : S.Address slot) (bound : Slot.formulaPeak ClaimCode.agrees < slot.arity) :
    S.fact (slot.form (values a.value body) ClaimCode.agrees) :=
  S.getAgreement a.agrees bound

end Site

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode