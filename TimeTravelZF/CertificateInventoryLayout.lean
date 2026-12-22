import TimeTravelZF.CertificateStoreApply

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

def loadFormula (k : Nat) (test price : Program 1) (scan₀ : Program 3) :=
  Formula.conj (solvent test (.var 7)) (FamilyCode.left (Dynamic.rows price scan₀ k (Term.var (n := 13))))

def unpackStock : Fin 13 → Term 17 :=
  rowArgs (.var 0) (.var 11) (.var 12) (.var 16) (.var 10) (.var 13)
    (.var 14) (.var 6) (.var 15) (.var 6) (.var 6) (.var 6) (.var 6)

def unpackCycle (k : Nat) : Fin 13 → Term 29 :=
  rowArgs (.var 21) (cycleRow k).log (cycleRow k).board (.var 20) (.var 27)
    (padLabels (.var 17) 2) (padLabels (.var 18) 2) (.var 10) (.var 19)
    (.var 10) (.var 10) (.var 10) (.var 10)

def cycleCargo (k : Nat) (price : Program 1) (scan₀ : Program 3) :=
  cargoAt price scan₀ (.var 20) k (.var 21) (.var 27)
    (cycleRow k).log (cycleRow k).board (padLabels (.var 17) 2)
    (padLabels (.var 18) 2) (.var 10) (.var 19)

theorem unpackLoad (k : Nat) (test price : Program 1) (scan₀ : Program 3)
    (f : Fin 13 → Term m) :
    (loadFormula k test price scan₀).subst f =
      .conj (solvent test (f 7)) (FamilyCode.left (Dynamic.rows price scan₀ k f)) := by
  unfold loadFormula solvent
  rw [Formula.subst,Stored.substValid,subL,subRows]
  rfl

theorem stockEq (k : Nat) (test price : Program 1) (scan₀ : Program 3) :
    (loadFormula k test price scan₀).subst unpackStock = stockAt k test price scan₀ := by
  rw [unpackLoad]
  rfl

theorem cycleEq (k : Nat) (test price : Program 1) (scan₀ : Program 3) :
    (loadFormula k test price scan₀).subst (unpackCycle k) =
      Formula.conj (solvent test (.var 10)) (cycleCargo k price scan₀) := by
  rw [unpackLoad]
  rfl

theorem cycleFinishEq (k : Nat) (price : Program 1) (scan₀ : Program 3) :
    Cycle.finish k (Cycle.fileAt price scan₀) =
      Formula.conj (cyclePhysical k) (cycleCargo k price scan₀) := by
  rfl

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode