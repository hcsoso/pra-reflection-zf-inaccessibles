import TimeTravelZF.CertificateDestinationPhysicalRows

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
open Template.Bundle.Destination (headerOk)

def directFromScreen (paid : S.Paid slot) (D : Spec localInputs k)
    (gt : 3 < slot.arity) (bound : Slot.formulaPeak (Cycle.law k) < slot.arity)
    (v : Admissible localInputs ν (layer B)) {J : Formula 29}
    (moving : S.fact (slot.form ν (FamilyCode.moving k)))
    (initial : S.fact (slot.form ν (Cycle.start k J)))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (hdr : headerOk localInputs k q (ν 0))
    (start : Proof localInputs (.eq (ν 0 28) (q 0)))
    (no : HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.denial.atArgs q)) :
    let slots := patch paid (slot.plug ν Transit.screenMap)
    let u := arrived k slots (padded ν 17) (padded ν 18) (q 1)
    Resources S k slots →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.premiseAt q u) := by
  intro slots u res
  let phys := screenPhysical paid gt bound v moving initial (vq 1) res
  exact screenPremises paid D (paddedOk v 17) (paddedOk v 18) vq hdr start no res phys

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode