import TimeTravelZF.CertificateDestinationClose

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 450000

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


def splitFour (A₁ A₂ A₃ A₄ : Formula 26)
    (v : Admissible localInputs σ (layer B))
    (h : S.fact (Pattern.form σ (A₁.conj (A₂.conj (A₃.conj A₄))))) :
    S.fact (Pattern.form σ A₁) × S.fact (Pattern.form σ A₂) ×
    S.fact (Pattern.form σ A₃) × S.fact (Pattern.form σ A₄) := by
  let ctx := S.inside.valid 0
  let a := Pattern.formProof v.valid A₁
  let b := Pattern.formProof v.valid A₂
  let c := Pattern.formProof v.valid A₃
  let d := Pattern.formProof v.valid A₄
  simp only [Pattern.form] at h
  let h₂ := Row.right ctx (andOk b (andOk c d)) h
  let h₃ := Row.right ctx (andOk c d) h₂
  exact ⟨Row.left ctx a h,h₂.left ctx b,h₃.left ctx c,h₃.right ctx d⟩

def advancedRow (k : Nat) := Provenance.nextRow k Transit.header Transit.row Transit.tree

def Resources.progress (res : Resources S k σ) :
    S.fact (Pattern.form σ (Inaccessible.Deduction.Permanent.Merge.Reserve.History.ready k
      Transit.header (advancedRow k))) ×
    S.fact (Pattern.form σ (.eq (advancedRow k).grade .one)) ×
    S.fact (Pattern.form σ (.eq (.binary (Inaccessible.game k).legal Transit.header.budget
      (advancedRow k).tape) .one)) ×
    S.fact (Pattern.form σ (.eq (.binary Inaccessible.proper Transit.row.tape (advancedRow k).tape) .one)) :=
  splitFour (Inaccessible.Deduction.Permanent.Merge.Reserve.History.ready k Transit.header (advancedRow k))
    (.eq (advancedRow k).grade .one)
    (.eq (.binary (Inaccessible.game k).legal Transit.header.budget (advancedRow k).tape) .one)
    (.eq (.binary Inaccessible.proper Transit.row.tape (advancedRow k).tape) .one) res.valid res.advanced

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode