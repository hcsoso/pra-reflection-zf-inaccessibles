import TimeTravelZF.CertificateInventoryLayout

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (physical carriedWith setJournal cargoWith)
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

theorem headBound {a b : Formula m} {N : Nat}
    (h : Slot.formulaPeak (.conj a b) < N) : Slot.formulaPeak a < N :=
  Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h

theorem tailBound {a b : Formula m} {N : Nat}
    (h : Slot.formulaPeak (.conj a b) < N) : Slot.formulaPeak b < N :=
  Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h

theorem unaryBound {f : Program 1} {t : Term m} {N : Nat}
    (h : Slot.termPeak (.unary f t) < N) : Slot.termPeak t < N :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Slot.below (fun _ : Fin 1 => Slot.termPeak t) 0) (Nat.le_max_right _ _)) h

theorem sizeBound {t s : Term m} {N : Nat}
    (h : Slot.formulaPeak (.eq (.unary Lists.size t) s) < N) : Slot.termPeak t < N :=
  unaryBound (f := Lists.size) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h)

theorem checkedBound {t : Term m} {q₀ : Program 2} {N : Nat}
    (h : Slot.formulaPeak (Inputs.Archive.Entries.allAt q₀ t .zero) < N) :
    Slot.termPeak t < N := by
  let g := Inputs.Archive.Entries.step q₀
  have a : Slot.termPeak (Inputs.bad g (TreeScan.Travel.size t) (TreeScan.Travel.pair t .zero)) < N :=
    Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h
  have b : Slot.termPeak (TreeScan.Travel.size t) < N :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Slot.below (fun i : Fin 2 => Slot.termPeak (Fin.cases (motive := fun _ => Term m) (TreeScan.Travel.size t) (fun _ => TreeScan.Travel.pair t .zero) i)) 0) (Nat.le_max_right _ _)) a
  exact unaryBound (f := Lists.size) b

theorem cycleFields (k : Nat) (bound : Slot.formulaPeak (Cycle.law k) < slot.arity) :
    Slot.termPeak (cycleRow k).log < slot.arity ∧
    Slot.termPeak (cycleRow k).board < slot.arity ∧
    Slot.termPeak (padLabels (.var (n := 29) 17) 2) < slot.arity := by
  have a := cycleBound k bound
  unfold cyclePhysical physical at a
  have b := headBound (headBound a)
  unfold Region.Heights.state Region.Heights.board Region.Heights.rows Region.Heights.archive at b
  have pages := checkedBound (tailBound b)
  have board := checkedBound (headBound b)
  have c : max (Slot.formulaPeak (Cycle.start k (.eq .zero .zero)))
      (Slot.formulaPeak (Cycle.finish k (.eq .zero .zero))) < slot.arity :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) bound
  have d : Slot.formulaPeak (Cycle.finish k (.eq .zero .zero)) < slot.arity :=
    Nat.lt_of_le_of_lt (Nat.le_max_right _ _) c
  unfold Cycle.finish carriedWith cargoWith setJournal cargoAt Symbolic.file at d
  dsimp only at d
  exact ⟨pages,unaryBound (f := .leftCode) board,
    sizeBound (headBound (tailBound (tailBound (tailBound d))))⟩

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode