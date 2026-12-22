import TimeTravelZF.CertificateStoreClose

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





set_option maxHeartbeats 200000


open Uniform.Fields (exprSub)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (physical)
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)


variable {ν : Slots 2 29} {t₀ p₀ : Term 2}

open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied
open ClaimCode.Operand.Closure.Archive
open ClaimCode.Operand.Closure.Archive.Descent
open Admission.Verify.Issue.Journal.Return (Spec)
variable {l₀ s₀ : Term 2}

open Admission.Verify.Issue.Journal.Return (Blueprint)
open Parameter.Slot (Ports)
open Template.Bundle.Destination (headerOk)
variable {input : Term 2}

open Admission.Verify.Issue.Journal (SiteRoom args)

def Resources.closeNumeric (res : Resources S k σ)
    (z₀ : Uniform.Fields) (P : Ports) (rest fallback : Program 3) (cmd : Program 2)
    (active : S.Active k ν) (sync : SameScreen ν σ)
    (budgetOk : Admission.Verify.Ceiling.HeaderBound localInputs k (layer B) (σ 0 0) input)
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (hs : Proof localInputs (expression (layer B) s₀))
    (vq : ∀ j, Proof localInputs (expression (layer B) (q j)))
    (hdr : headerOk localInputs k q (arrived k σ l₀ t₀ (q 1))) :
    let plan := Blueprint.actual k z₀ P rest fallback cmd
    let D := plan.spec (Blueprint.actualValid (Ξ := localInputs) k z₀ P rest fallback cmd)
    let v := bank k σ (σ 0 18) (numericFrame (Walk.var 1))
    let t := cargo k σ l₀ t₀ s₀ (q 1)
    Slot.formulaPeak (FamilyCode.pages k) < D.slot.arity →
    SiteRoom k D.slot →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.reserve.atArgs (Admission.Verify.Issue.Journal.args v .zero .zero t)) →
    HistoryRow L localInputs (layer B) (S.inside.tail 0)
      (D.premiseAt q (arrived k σ l₀ t₀ (q 1))) →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) bottom := by
  intro plan D v t low room reserve prem
  let record := res.numericRecord active sync l₀ t₀ s₀ (q 1)
  let ok := res.cargoOk hl ht hs (vq 1)
  let acc := res.cargoAccount (frame := numericFrame (Walk.var 1)) (l₀ := l₀) (t₀ := t₀) (s₀ := s₀) (p₀ := q 1)
    budgetOk (res.valid.valid 0 18) record.denial.frame
  let store := res.numericStore D room l₀ t₀ s₀ (q 1) ok reserve
  let no := D.exclusionAt low (Spec.fixedOk acc.valid ok) (res.arrivedOk hl ht (vq 1))
    vq (cargoAgreement k σ l₀ t₀ s₀ (q 1) (σ 0 18) (numericFrame (Walk.var 1))) hdr record.denial.ctx prem
  exact Blueprint.useHistoryStore (v := v) (t := t) k z₀ P rest fallback cmd acc ok record store no

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode