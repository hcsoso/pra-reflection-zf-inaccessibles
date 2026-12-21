import TimeTravelZF.CertificateRouteBring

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
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs.Archive.Links (sourceF)
open TreeScan.Travel.Funding (required)
open Inaccessible.Induction.Provenance (pageBalance)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (pageOf)
variable {m : Nat}


def chargeLaw := Formula.imp ClaimCode.shape (.imp localCharge needed)

def chargeProof : Proof [] chargeLaw := by
  refine .impIntro (.impIntro ?_)
  let Γ := [localCharge,ClaimCode.shape]
  have h : Proof Γ ClaimCode.shape := .logical (.premise (.succ .zero))
  exact TreeScan.replaceBound (.refl _) (mapOne .succ h.conjRight) (.logical (.premise .zero))

def chargeProcedure {s : Slot 2} (b : Slot.formulaPeak chargeLaw < s.arity) :
    Procedure s [] chargeLaw := by
  have p := Procedure.fixed (slot := s) (Γ := []) Term.var chargeProof b
  rw [Formula.subst_var] at p
  exact p

theorem chargeAt (s : Slot 2) (σ : Slots 2 m) (t : Term m) :
    s.form (Pattern.extend (Pattern.extend σ)) (charge t).weaken.weaken =
      s.form (values (fun d => s.expr (σ d) t) body) localCharge := by
  rw [chargeWeaken,chargeWeaken]
  let f : Fin 3 → Term (m+2) := fun _ => rise (rise t)
  let τ := Pattern.extend (Pattern.extend σ)
  have h := s.plugForm τ f localCharge
  rw [chargeSub] at h
  refine h.symm.trans ?_
  let v := values (fun d => s.expr (σ d) t) body
  let g := fun _ : Fin 3 => Term.var (n := 3) 0
  have e : s.plug τ f = s.plug v g := by
    funext d i
    change s.expr (Pattern.extend (Pattern.extend σ) d) ((t.rename Fin.succ).rename Fin.succ) =
      s.expr (σ (2+d)) t
    rw [s.underExpr,s.underExpr,Nat.add_comm 2 d]
  rw [e,s.plugForm,chargeSub]
  rfl

namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}

def Address.paid (a : S.Address s) (bound : Slot.formulaPeak chargeLaw < s.arity)
    (shape : Slot.formulaPeak ClaimCode.shape < s.arity)
    (credit : S.fact (s.form (values a.value body) localCharge)) :
    S.fact (s.form (values a.value body) needed) := by
  have law := S.applyProcedure a.valid a.good (chargeProcedure bound)
  have ctx := S.inside.valid 0
  have rhs := s.formulaOk a.good a.valid needed
  have mid := arrowOk (s.formulaOk a.good a.valid localCharge) rhs
  exact ⟨_,applyRow ctx rhs (applyRow ctx mid law.check (a.compatible shape).check) credit.check⟩

end Site

end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode