import TimeTravelZF.CertificateRouteRelocate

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


open Pattern (substCons substNum replace substExtend)
open Compiler.Layout (localInputs)
open Template.Root (rootShift rootSubst unary table)

theorem subRoot (w x : Term 2) (d : Nat) :
    (RootCode.root w x d).subst ρ = RootCode.root (w.subst ρ) (x.subst ρ) d := by
  simp only [RootCode.root,RootCode.guardTerm,RootCode.application,appCode,substCons,
    Term.subst_one,Term.subst_ternary,Term.subst_binary,substWidth,substNum]

theorem subTable (x : Term 2) :
    (Layout.tableTerm x).subst ρ = Layout.tableTerm (x.subst ρ) := by
  simp only [Layout.tableTerm,Layout.applyOne,appCode,substCons,substNum,Term.subst_one,
    Term.subst_zero]

theorem subPrice (k : Nat) (x : Term 2) :
    (Layout.priced k x).subst ρ = Layout.applyOne ((Layout.symbol k).subst ρ) (x.subst ρ) := by
  simp only [Layout.priced,Layout.applyOne,appCode,substCons,Term.subst_one,Term.subst_zero]

def packedArgs (k : Nat) (w x : Term 2) :
    Admissible localInputs (replace ρ (Layout.arguments k (RootCode.root w x))) (w.subst ρ) where
  valid := localValid (Template.Root.arguments (Δ₂ := Uniform.hypotheses) k w x).valid
  stable := by
    constructor
    · intro d j le i
      have h := rootShift (Δ := localInputs) (w.subst ρ) (x.subst ρ) d j le
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i <;>
        simp only [replace,Layout.arguments,Fin.cases_zero,Fin.cases_succ,subPrice,subTable,subRoot]
      · exact h
      · exact unary .shift _ h
      · exact table .shift h
    · intro d j le i t
      have h := rootSubst (Δ := localInputs) (w.subst ρ) (x.subst ρ) d j le t
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i <;>
        simp only [replace,Layout.arguments,Fin.cases_zero,Fin.cases_succ,subPrice,subTable,subRoot]
      · exact h
      · exact unary (.inst t) _ h
      · exact table (.inst t) h

def packedFrame (k : Nat) (w x : Term 2) :
    Admissible localInputs (replace ρ (Layout.slotsFor k (RootCode.root w x)))
      (FamilyCode.inner (w.subst ρ)) := by
  rw [Layout.slotsFor,subPlug,substExtend,substExtend]
  exact (packedArgs k w x).up.up.plug _

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode