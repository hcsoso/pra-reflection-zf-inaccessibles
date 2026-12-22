import TimeTravelZF.CertificateRelocateDistance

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

open Uniform.Fields (headerWidth)
open Admission.Verify.Issue.Journal.Return (Spec)

/-- The observed distance in the certificate already measures from the
original tape. Neither the numerical hypothesis nor the start state is
required again in the service context. -/
def certifiedPremises (D : Session) (plan : Spec localInputs D.k) (paid : S.Paid slot)
    (gt : 3 < slot.arity)
    (width : Slot.formulaPeak (Transit.issueLaw D.k) < slot.arity)
    (headroom : headerWidth D.k ≤ slot.arity)
    (bound : Slot.formulaPeak (Cycle.law D.k) < slot.arity)
    (v : Admissible localInputs τ (layer B))
    (p base a table t prev : Term m)
    (start : Proof localInputs (.eq (slot.expr (τ 0) prev) (q 0)))
    (input : Proof localInputs (.eq (slot.expr (τ 0) p) (q 1)))
    (price : Proof localInputs (.eq (slot.expr (τ 0) (.unary D.fuel p)) (q 2)))
    (tab : Proof localInputs (.eq (slot.expr (τ 0) table) (q 3)))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (cert : S.fact (slot.form τ (D.certified p base a table t prev)))
    (no : HistoryRow L localInputs (layer B) (S.inside.tail 0) (plan.denial.atArgs q)) :
    let slots := patch paid (slot.plug τ (D.transitMap p a table t))
    let data := slot.plug τ (D.cycleMap p a table t)
    let u := arrived D.k slots (padded data 17) (padded data 18) (q 1)
    Resources S D.k slots →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) (plan.premiseAt q u) := by
  intro slots data u res
  let valid := slot.plugOk paid.address.good v (D.cycleMap p a table t)
  let proper := certifiedEdge (L := L) D paid gt width v p base a table t prev start cert
  let phys := trialPhysical D paid gt bound v p base a table t prev cert (vq 1) res
  let hdr := transitHeader (l₀ := padded data 17) (t₀ := padded data 18)
    D paid headroom p a table t input price tab
  exact res.premises plan (paddedOk valid 17) (paddedOk valid 18) (vq 1) vq hdr phys proper no

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode