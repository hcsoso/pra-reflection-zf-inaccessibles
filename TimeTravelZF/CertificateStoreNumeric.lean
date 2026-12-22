import TimeTravelZF.CertificateStoreComplete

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


theorem positiveEq (σ : Slots 2 26) (e : Term 26) (f : Term 2) :
    Pattern.form σ (lower e .one) = Spec.positiveKey (Pattern.expr (σ 0) e) f := by
  rfl

def Resources.positive (res : Resources S k σ) :
    S.fact (Spec.positiveKey (Pattern.expr (σ 0) (pair k).key) (Walk.var 1)) := by
  rw [← positiveEq]
  exact res.prepared.right (S.inside.valid 0) (Pattern.formProof res.valid.valid (lower (pair k).key .one))

def Resources.numericStore (res : Resources S k σ)
    (D : Spec localInputs k) (room : SiteRoom k D.slot) (l t s p : Term 2)
    (ok : ∀ j, Proof localInputs (expression (layer B) (cargo k σ l t s p j))) :
    let v := bank k σ (σ 0 18) (numericFrame (Walk.var 1))
    let tail := cargo k σ l t s p
    HistoryRow L localInputs (layer B) (S.inside.tail 0)
      (D.reserve.atArgs (Admission.Verify.Issue.Journal.args v .zero .zero tail)) →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.storeAt v tail) := by
  intro v tail reserve
  have hv := bankOk (B := B) res.valid.valid res.logOk (numericOk S.challenge.frame) k
  exact D.completeStore (v := v) (t := tail) (x := Walk.var 1) room S.challenge.ctx hv ok
    S.challenge.frame rfl (res.preparedStore l t s p (numericFrame (Walk.var 1))) res.positive reserve

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode