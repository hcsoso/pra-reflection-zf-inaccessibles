import TimeTravelZF.CertificateRouteProcedures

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


open Pattern (substCons substNum substArgs substExpr replace substExtend)
open Compiler.Layout (localInputs)
open Parameter (recursion)
variable {m j : Nat}

mutual
  theorem subCode {m : Nat} (s : Slot 2) (f : Program m) :
      (s.code f).subst ρ = (relocate s).code f := by
    match f with
    | .zero _ | .succ | .proj _ => exact substNum ρ _
    | @Program.comp q l f xs =>
      rw [Slot.code,Slot.code]
      by_cases h : s.marked l q
      · rw [ite_eq_left h,ite_eq_left (show (relocate s).marked l q from h)]
        rfl
      · rw [ite_eq_right h,ite_eq_right (show ¬(relocate s).marked l q from h)]
        simp only [Fuel.compose,substCons,substNum,subCode s f,subMany s xs]
    | .recNat f g =>
      rw [Slot.code,Slot.code,Slot.recOutput,Slot.recOutput]
      change (match Slot.recTag s.arity f with
        | none => recursion (s.code f) (s.code g)
        | some i => RootCode.gate (s.unarySymbols i)).subst ρ =
          match Slot.recTag s.arity f with
          | none => recursion ((relocate s).code f) ((relocate s).code g)
          | some i => RootCode.gate ((relocate s).unarySymbols i)
      cases Slot.recTag s.arity f with
      | none => simp only [recursion,substCons,substNum,subCode s f,subCode s g]
      | some i =>
        simp only [RootCode.gate,RootCode.guardTerm,Term.subst_ternary,Term.subst_binary,
          Term.subst_one,substNum]
        rfl

  theorem subMany {m j : Nat} (s : Slot 2) (v : Arguments m j) :
      (s.many v).subst ρ = (relocate s).many v := by
    match v with
    | .nil => exact Term.subst_zero ρ
    | .cons f fs => rw [Slot.many,Slot.many,substCons,subCode,subMany]
end

theorem subExpr (s : Slot 2) (v : Fin m → Term 2) (t : Term m) :
    (s.expr v t).subst ρ = (relocate s).expr (fun i => (v i).subst ρ) t := by
  induction t with
  | var i => rfl
  | app f xs ih =>
    simp only [Slot.expr,appCode,substCons,Term.subst_one,substNum,subCode,substArgs,ih]

theorem subPlug (σ : Slots 2 m) (f : Fin j → Term m) :
    replace ρ (Pattern.plug σ f) = Pattern.plug (replace ρ σ) f := by
  funext d i
  exact substExpr ρ _ _

def localValid {σ : Slots 2 m} {v : Term 2} (h : Pattern.Valid Uniform.hypotheses v σ) :
    Pattern.Valid localInputs (v.subst ρ) (replace ρ σ) := by
  intro d i
  have p := liftProof (h d i)
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one,substWidth] at p
  exact p

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode