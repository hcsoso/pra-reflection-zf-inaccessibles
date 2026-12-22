import TimeTravelZF.CertificateDestinationWrite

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
def mask (i : Fin 26) : Term 26 := if i.val < 23 then .var i else .var 0

theorem preserveLog (k : Nat) :
    (advancedRow k).log.subst mask = (advancedRow k).log := by
  unfold advancedRow
  rw [advanceLog]
  rfl

theorem preserveBoard (k : Nat) :
    (advancedRow k).board.subst mask = (advancedRow k).board := by
  unfold advancedRow
  rw [advanceBoard]
  rfl

def synchronized (ν : Slots 2 29) (σ : Slots 2 26) :=
  ∀ i : Fin 26, i.val < 23 →
    Proof localInputs (.eq (Pattern.expr (ν 0) (Transit.screenMap i)) (σ 0 i))

def synchronized.read {ν : Slots 2 29} (h : synchronized ν σ) (e : Term 26)
    (fixed : e.subst mask = e) :
    Proof localInputs (.eq (Pattern.expr (ν 0) (e.subst Transit.screenMap))
      (Pattern.expr (σ 0) e)) := by
  rw [exprSub,← fixed,exprSub,exprSub]
  apply Template.Alignment.expr
  intro i
  unfold mask
  split
  · exact h i (by assumption)
  · exact h 0 (by decide)

def directSync {τ₀ : Slots 2 29} (paid : S.Paid slot) :
    synchronized τ₀ (patch paid (slot.plug τ₀ Transit.screenMap)) := by
  intro i hi
  unfold patch
  split
  · omega
  split
  · omega
  split
  · omega
  unfold Transit.screenMap
  exact .refl _

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode