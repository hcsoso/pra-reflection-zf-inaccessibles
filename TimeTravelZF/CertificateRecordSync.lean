import TimeTravelZF.CertificateRelocateExitFinish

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

def SameScreen (ν : Slots 2 29) (σ : Slots 2 26) :=
  ∀ i : Fin 26, i.val < 23 → Pattern.expr (ν 0) (Transit.screenMap i) = σ 0 i

theorem SameScreen.read (h : SameScreen ν σ) (e : Term 26)
    (fixed : e.subst mask = e) :
    Pattern.expr (ν 0) (e.subst Transit.screenMap) = Pattern.expr (σ 0) e := by
  rw [exprSub,← fixed,exprSub,exprSub]
  refine congrArg (fun f => Pattern.expr f e) ?_
  funext i
  unfold mask
  split
  · exact h i (by assumption)
  · exact h 0 (by decide)

theorem sameDirect (paid : S.Paid slot) :
    SameScreen ν (patch paid (slot.plug ν Transit.screenMap)) := by
  intro i hi
  unfold patch
  split
  · omega
  split
  · omega
  split
  · omega
  unfold Transit.screenMap
  rfl

theorem sameTrial (D : Session) (paid : S.Paid slot) (τ : Slots 2 m) (p a table t : Term m) :
    SameScreen (slot.plug τ (D.cycleMap p a table t))
      (patch paid (slot.plug τ (D.transitMap p a table t))) := by
  intro i hi
  unfold patch
  split
  · omega
  split
  · omega
  split
  · omega
  have e := slot.plugTerm τ (D.cycleMap p a table t) (Transit.screenMap i)
  rw [cycleTransit D p a table t i hi] at e
  change _ = slot.expr (τ 0) (D.transitMap p a table t i)
  unfold Transit.screenMap at e ⊢
  rw [← e]
  rfl

theorem SameScreen.pages (h : SameScreen ν σ) (k : Nat) :
    Pattern.expr (ν 0) (cycleRow k).log = Pattern.expr (σ 0) (advancedRow k).log := by
  have e := h.read _ (preserveLog k)
  unfold advancedRow at e
  rw [advanceLog] at e
  exact e

theorem SameScreen.board (h : SameScreen ν σ) (k : Nat) :
    Pattern.expr (ν 0) (cycleRow k).board = Pattern.expr (σ 0) (advancedRow k).board := by
  have e := h.read _ (preserveBoard k)
  unfold advancedRow at e
  rw [advanceBoard] at e
  exact e

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode