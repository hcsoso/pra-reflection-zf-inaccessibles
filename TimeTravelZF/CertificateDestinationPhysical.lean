import TimeTravelZF.CertificateDestinationSync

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

def cycleRow (k : Nat) :=
  nextRow k (Full.contextAt Term.var) (Full.decodeAll Term.var).current
    (Full.decodeAll Term.var).receiverTree

def cyclePhysical (k : Nat) :=
  physical k (cycleRow k).log (cycleRow k).board (padLabels (.var 17) 2)

def writeMap (k : Nat) (i : Fin 29) : Term 29 :=
  if i = 0 then (advancedRow k).log.subst Transit.screenMap
  else if i = 1 then (advancedRow k).board.subst Transit.screenMap
  else if i = 17 then padLabels (.var 17) 2 else .var 0

theorem writePhysical (k : Nat) :
    (FamilyCode.physical k).subst (writeMap k) = cyclePhysical k := by
  unfold FamilyCode.physical FamilyCode.fixed Layout.scheme
  simp only [subL,subR,Full.subScheme,Term.subst]
  have e₀ : writeMap k 0 = (cycleRow k).log := by
    change (nextRow k Transit.header Transit.row Transit.tree).log.subst Transit.screenMap = _
    rw [advanceLog]
    rfl
  have e₁ : writeMap k 1 = (cycleRow k).board := by
    change (nextRow k Transit.header Transit.row Transit.tree).board.subst Transit.screenMap = _
    rw [advanceBoard]
    rfl
  change physical k (writeMap k 0) (writeMap k 1) (writeMap k 17) = _
  rw [e₀,e₁]
  rfl

def keepPhysical (i : Fin 29) : Fin 29 :=
  if i = 0 ∨ i = 1 ∨ i = 17 then i else 0

theorem keepEq (k : Nat) :
    (FamilyCode.physical k).subst (fun i => .var (keepPhysical i)) = FamilyCode.physical k := by
  unfold FamilyCode.physical FamilyCode.fixed Layout.scheme
  simp only [subL,subR,Full.subScheme,Term.subst]
  rfl

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode