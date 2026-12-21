import TimeTravelZF.CertificatePageResources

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

/-- The first six fields stay fixed while the log and receiver vary. -/
def bank (k : Nat) (σ : Slots 2 26) (log frame : Term 2) : Fin 8 → Term 2 :=
  let read := Pattern.expr (σ 0)
  Fin.cases (read Transit.header.budget)
    (Fin.cases (read (pair k).key)
      (Fin.cases (read (pair k).mark)
        (Fin.cases (page k σ)
          (Fin.cases (read (pair k).first)
            (Fin.cases (read (pair k).second) (Fin.cases log (Fin.cases frame Fin.elim0)))))))

variable {log frame : Term 2}
def bankOk (v : Pattern.Valid localInputs (layer B) σ)
    (hl : Proof localInputs (expression (layer B) log))
    (hf : Proof localInputs (expression (layer B) frame)) (k : Nat) :
    ∀ j, Proof localInputs (expression (layer B) (bank k σ log frame j)) := by
  have ok := Pattern.exprProof (σ 0) (v 0)
  intro j
  exact Fin.cases (ok Transit.header.budget)
    (Fin.cases (ok (pair k).key)
      (Fin.cases (ok (pair k).mark)
        (Fin.cases (ok (pair k).page)
          (Fin.cases (ok (pair k).first)
            (Fin.cases (ok (pair k).second) (Fin.cases hl (Fin.cases hf (fun i => Fin.elim0 i)))))))) j

open Admission.Verify.Issue (Accepted entry fill)
open AnswerCode.Route.Enumeration (position)
open AnswerCode.Route.Plan (catalogue)
variable {i a d : Term 2}

def Resources.issueAt (r : Resources S k σ) (z : Uniform.Fields)
    (hl : Proof localInputs (expression (layer B) log))
    (hf : Proof localInputs (expression (layer B) frame))
    (pos : Proof localInputs (Enumeration.position (catalogue source) d (cons .one a)))
    (scope : Proof localInputs (Bounds.inForm i (cons .one a)))
    (pay : S.fact (covers (page k σ) (cons .one a))) :
    Accepted localInputs z (layer B) (S.inside.tail 0) (Admission.Verify.Issue.entry k (Admission.Verify.Issue.fill (bank k σ log frame) a d)) a d :=
  Admission.Verify.Issue.issue z k (S.inside.valid 0)
    (bankOk (B := B) r.valid.valid hl hf k) pos scope pay

def Resources.logOk (r : Resources S k σ) :
    Proof localInputs (expression (layer B) (σ 0 18)) :=
  r.valid.valid 0 18

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
