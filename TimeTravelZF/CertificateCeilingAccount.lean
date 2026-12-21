import TimeTravelZF.CertificateCeilingActive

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




open Walk (var raisedNext raisedZero)


open Compiler.Layout (localInputs)
open Inaccessible.Induction


open Inaccessible.Induction.Provenance.Frozen

namespace Site
variable {B : Compiler.Layout} {S : Site B} {s : Slot 2}


namespace Trip
variable {k : Nat} (p : S.Paid s) {σ : Slots 2 26}




open Pattern (extend replace)




open Provenance (afterPair afterSite advanced)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Frame (fuel)
open Admission.Verify.Issue (covers available)
open SourceProgram (value)
variable {m : Nat} {τ : Slots 2 m} {A : Formula m}

namespace Issued

open Admission.Verify.Ceiling (HeaderBound)
open ClaimCode.Operand.Closure.Archive.Descent (Positive)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
variable {w g input pos y i a : Term 2}

structure Account (k : Nat) (w input : Term 2) (v : Fin 8 → Term 2) (pages board : Term 2) where
  header : HeaderBound localInputs k w (v 0) input
  valid : ∀ j, Proof localInputs (expression w (v j))
  pagesOk : Proof localInputs (expression w pages)
  boardOk : Proof localInputs (expression w board)

def Resources.account (res : Resources S k σ)
    (bound : HeaderBound localInputs k (layer B) (σ 0 0) input)
    {log frame : Term 2} (hl : Proof localInputs (expression (layer B) log))
    (hf : Proof localInputs (expression (layer B) frame)) :
    Account k (layer B) input (bank k σ log frame)
      (Pattern.expr (σ 0) (destination k).pages) (Pattern.expr (σ 0) (destination k).board) :=
  ⟨bound,bankOk (B := B) res.valid.valid hl hf k,
    Pattern.exprProof (σ 0) (res.valid.valid 0) _,Pattern.exprProof (σ 0) (res.valid.valid 0) _⟩

namespace Account
variable {v : Fin 8 → Term 2} {pages board : Term 2}

def shift (h : Account k w input v pages board) :
    Account k (.unary .succ w) (up input) (fun j => up (v j)) (up pages) (up board) :=
  ⟨h.header.shift,fun j => Instancing.shiftOk (h.valid j),Instancing.shiftOk h.pagesOk,
    Instancing.shiftOk h.boardOk⟩

def revise (v : Fin 8 → Term 2) (log frame : Term 2) (j : Fin 8) :=
  if j = 6 then log else if j = 7 then frame else v j

def update (h : Account k w input v pages board) {log frame : Term 2}
    (hl : Proof localInputs (expression w log)) (hf : Proof localInputs (expression w frame)) :
    Account k w input (revise v log frame) pages board := by
  refine ⟨h.header,?_,h.pagesOk,h.boardOk⟩
  intro j
  unfold revise
  split
  · exact hl
  · split
    · exact hf
    · exact h.valid j

def save (h : Account k w input v pages board) (z : Uniform.Fields)
    (p : Positive localInputs w g (v 3) source pos (v 7) y i (cons .one a)) :=
  (p.fundedSave z k h.valid h.pagesOk h.boardOk h.header,
    Admission.Verify.Issue.reserveChild p.ctx p.pageOk p.scope p.fuel)

end Account

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
