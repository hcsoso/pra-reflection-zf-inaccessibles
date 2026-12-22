import TimeTravelZF.CertificateDestinationCycleSync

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

def padded (ν : Slots 2 29) (i : Fin 29) := Pattern.expr (ν 0) (padLabels (.var i) 2)

def paddedOk (v : Admissible localInputs ν (layer B)) (i : Fin 29) :
    Proof localInputs (expression (layer B) (padded ν i)) :=
  Pattern.exprProof _ (v.valid 0) _

def written (ν : Slots 2 29) (k : Nat) (j : Fin 29) := Pattern.expr (ν 0) (writeMap k j)

def synchronized.recover (h : synchronized ν σ) (k : Nat) (t p : Term 2) (i : Fin 29) :
    Proof localInputs (.eq (written ν k (keepPhysical i))
      (arrived k σ (padded ν 17) t p (keepPhysical i))) := by
  have a : Proof localInputs (.eq (written ν k 0) (arrived k σ (padded ν 17) t p 0)) :=
    h.read _ (preserveLog k)
  by_cases e : i = 0
  · subst i
    exact a
  by_cases f : i = 1
  · subst i
    exact h.read _ (preserveBoard k)
  by_cases g : i = 17
  · subst i
    exact .refl _
  rw [show keepPhysical i = 0 by simp [keepPhysical,e,f,g]]
  exact a

def physicalProject {u : Fin 29 → Term 2} (k : Nat)
    (v : ∀ i, Proof localInputs (expression (layer B) (u i))) :
    Proof localInputs (.eq (Pattern.form (canonical u) (FamilyCode.physical k))
      (Pattern.form (canonical (fun i => u (keepPhysical i))) (FamilyCode.physical k))) := by
  have e := Template.Alignment.specializePlain (directValid v) (fun i => Term.var (keepPhysical i))
    (FamilyCode.physical k)
  rw [keepEq] at e
  exact e

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode