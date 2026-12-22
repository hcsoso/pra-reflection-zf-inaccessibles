import TimeTravelZF.CertificateDestinationScreenCase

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



open Provenance.Restart.Cutoff.Guarded.Dynamic (subL subR)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Alignment.specializePlain)
open ClaimCode.Path.ArithmeticRead renaming direct → canonical

open Template.Bundle (Family front)
open Provenance.Restart.Cutoff.Guarded
open Provenance.Restart.Cutoff.Guarded.Dynamic
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open Provenance
variable {slot : Slot 2} {q : Fin 4 → Term 2}





set_option maxHeartbeats 1500000


open Uniform.Fields (exprSub)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (physical)
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)


variable {ν : Slots 2 29} {t₀ p₀ : Term 2}

open Admission.Verify.Issue.Journal.Return (Spec)
open Uniform.Fields (headerWidth)

def trialFromCertificate {τ₁ : Slots 2 (m+1)}
    (D : Session) (plan : Spec localInputs D.k) (room : LoadRoom D.k slot)
    (width : Slot.formulaPeak (Transit.issueLaw D.k) < slot.arity)
    (headroom : headerWidth D.k ≤ slot.arity)
    (paid : S.Paid slot) (v : Admissible localInputs τ₁ (layer B))
    (p labels base aux y z : Term m) (src : History.Row m)
    (start : Proof localInputs (.eq (slot.expr (τ₁ 0) (rise src.tape)) (q 0)))
    (input : Proof localInputs (.eq (slot.expr (τ₁ 0) (rise p)) (q 1)))
    (price : Proof localInputs (.eq (slot.expr (τ₁ 0) (.unary D.fuel (rise p))) (q 2)))
    (tab : Proof localInputs (.eq (slot.expr (τ₁ 0) (rise y)) (q 3)))
    (bound : Slot.formulaPeak (Cycle.law D.k) < slot.arity)
    (cert : S.fact (slot.form τ₁ (Slot.resultAt D p labels base aux y z src)))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (ready : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (slot.form τ₁ (Restart.available D.k (History.header (startInput D.fuel D.k (rise p)))
        (promoted src) (rise labels))))
    (num : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (slot.form τ₁ (D.numerical (rise (Restart.payload p src labels (TreeScan.Travel.pair base aux)))
        (rise y) (rise z) (.var 0))))
    (no : HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (plan.denial.atArgs q)) :
    let slots := patch paid (slot.plug τ₁ (Slot.trialMap D p labels base aux y z src))
    let x := rise (Restart.payload p src labels (TreeScan.Travel.pair base aux))
    let last := D.loop x (rise z) (.var 0)
    let data := slot.plug τ₁ (D.cycleMap (rise p) x (rise y) last)
    let u := arrived D.k slots (padded data 17) (padded data 18) (q 1)
    Resources S D.k slots →
    HistoryRow (Inaccessible.Induction.language D.k) localInputs (layer B) (S.inside.tail 0)
      (plan.premiseAt q u) := by
  intro slots x last data u res
  let phys := trialPhysical D paid room.wide bound v (rise p) (rise base) x (rise y) last
    (rise src.tape) cert (vq 1) res
  let dataOk := slot.plugOk paid.address.good v (D.cycleMap (rise p) x (rise y) last)
  exact trialPremises D plan room width headroom paid v p labels base aux y z src
    start input price tab (paddedOk dataOk 17) (paddedOk dataOk 18) vq ready num no res phys

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode