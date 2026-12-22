import TimeTravelZF.CertificateInventoryCompare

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

def Resources.inventoryEq (res : Resources S k σ)
    (good : slot.Good localInputs) (bound : Slot.formulaPeak (Cycle.law k) < slot.arity)
    (v : Admissible localInputs ν (layer B)) (h : SameScreen ν σ)
    (hp : Proof localInputs (expression (layer B) p₀)) (input : Proof localInputs (.eq (ν 0 20) p₀))
    (test price : Program 1) (scan₀ : Program 3) :
    Proof localInputs (.eq
      (slot.form ν (.conj (solvent test (.var 10)) (cycleCargo k price scan₀)))
      (slot.form (canonical (inventoryArgs k σ ν p₀)) (stockAt k test price scan₀))) := by
  have e := compareMarked (B := B) good v (directValid (res.inventoryValid v hp))
    (unpackCycle k) unpackStock (h.alignStock bound input) (loadFormula k test price scan₀)
  rw [cycleEq,stockEq] at e
  exact e

def Resources.inventory (res : Resources S k σ)
    (good : slot.Good localInputs) (bound : Slot.formulaPeak (Cycle.law k) < slot.arity)
    (v : Admissible localInputs ν (layer B)) (h : SameScreen ν σ)
    (hp : Proof localInputs (expression (layer B) p₀)) (input : Proof localInputs (.eq (ν 0 20) p₀))
    (cash : HistoryRow L localInputs (layer B) (S.inside.tail 0) (slot.form ν (solvent test (.var 10))))
    (row : S.fact (slot.form ν (Cycle.finish k (Cycle.fileAt price scan₀)))) :
    HistoryRow L localInputs (layer B) (S.inside.tail 0)
      (slot.form (canonical (inventoryArgs k σ ν p₀)) (stockAt k test price scan₀)) := by
  rw [cycleFinishEq] at row
  let ctx := S.inside.valid 0
  let money := (slot.scope good).syntaxOk v (solvent test (.var 10))
  let ok := (slot.scope good).syntaxOk v (cycleCargo k price scan₀)
  let data := Row.right ctx ok row
  let rule := (pairLaw ctx money ok).history L
  let combined := (rule.apply cash).apply (data.history L)
  exact combined.cast (res.inventoryEq good bound v h hp input test price scan₀)

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode