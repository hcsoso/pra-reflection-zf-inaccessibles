import TimeTravelZF.CertificateInventoryIssue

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

open ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied
open ClaimCode.Operand.Closure.Archive
open ClaimCode.Operand.Closure.Archive.Descent
open Admission.Verify.Issue.Journal.Return (Spec)
variable {l₀ s₀ : Term 2}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Checked (stockAt live freeAt respond world)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming sites → oldSites
open Provenance.Restart.Cutoff.Guarded.Mode.Screen (site)
open Frozen (rowArgs)
open TreeScan.Travel
open Template.Alignment (specialize markedForm)
open Admission.Verify.Issue.Journal (siteList)
variable {test price : Program 1} {scan₀ : Program 3}
set_option maxHeartbeats 260000
set_option pp.maxSteps 320

open JournalExtension (book)
open Admission.Verify.Issue.Journal (answerTable)

theorem SameScreen.siteEq (h : SameScreen ν σ)
    (slot : Slot 2) (k : Nat) (p : Term 2) (raw gate : Program 1) :
    slot.form ν (oldSites (site k raw gate) (.var 10)) =
    slot.form (canonical (inventoryArgs k σ ν p)) (siteList k raw gate (.var 6)) := by
  have e : ν 0 10 = σ 0 18 := h 18 (by decide)
  have read {m : Nat} (τ : Slots 2 m) (j : Fin m) :
      slot.form τ (oldSites (site k raw gate) (.var j)) =
      slot.form (canonical (fun _ : Fin 1 => τ 0 j)) (oldSites (site k raw gate) (.var 0)) := by
    rfl
  unfold siteList
  rw [read ν,read (canonical _),e]
  rfl

def Resources.reserve (res : Resources S k σ) (D : Spec localInputs k)
    (bound : Slot.formulaPeak (Cycle.law k) < D.slot.arity)
    (v : Admissible localInputs ν (layer B)) (h : SameScreen ν σ)
    (hp : Proof localInputs (expression (layer B) p₀)) (input : Proof localInputs (.eq (ν 0 20) p₀))
    (cash : HistoryRow L localInputs (layer B) (S.inside.tail 0) (D.slot.form ν (solvent D.test (.var 10))))
    (sites : HistoryRow L localInputs (layer B) (S.inside.tail 0)
      (D.slot.form ν (oldSites (site k D.raw D.gate) (.var 10))))
    (log : HistoryRow L localInputs (layer B) (S.inside.tail 0) (book (ν 0 10) D.guard answerTable))
    (row : S.fact (D.slot.form ν (Cycle.finish k (Cycle.fileAt D.fuel D.scanner)))) :
    HistoryRow L localInputs (layer B) (S.inside.tail 0)
      (D.reserve.atArgs (inventoryArgs k σ ν p₀)) := by
  let stock := res.inventory D.good bound v h hp input
    (test := D.test) (price := D.fuel) (scan₀ := D.scanner) cash row
  rw [h.siteEq D.slot k p₀] at sites
  have e : ν 0 10 = σ 0 18 := h 18 (by decide)
  rw [e] at log
  exact D.reserveIntro (S.inside.valid 0) (res.inventoryValid v hp) stock sites log

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode