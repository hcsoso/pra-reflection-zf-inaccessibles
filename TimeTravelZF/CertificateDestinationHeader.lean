import TimeTravelZF.CertificateDestinationTrialMap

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





open Template.Bundle.Destination (headerOk exterior)
open Uniform.Fields (headPattern patternHead exprSub headerWidth)
variable {l₀ t₀ : Term 2}

theorem exteriorRead (k : Nat) (q : Fin 4 → Term 2) (t : Term 2)
    (i : Fin 29) (hi : 21 ≤ i.val ∧ i.val < 27) :
    exterior k (q 1) (q 2) (q 3) t i =
    Pattern.expr (twoSlots (q 1) (q 2)) (headPattern k i) := by
  unfold exterior
  rw [patternHead k i hi,exprSub]
  apply congrArg (fun σ => Pattern.expr σ (headPattern k i))
  funext j
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) j

def headerFromSix (tab : Proof localInputs (.eq (σ 0 17) (q 3)))
    (six : ∀ i : Fin 29, 21 ≤ i.val ∧ i.val < 27 →
      Proof localInputs (.eq (postArgs k σ i)
        (Pattern.expr (twoSlots (q 1) (q 2)) (headPattern k i)))) :
    headerOk localInputs k q (arrived k σ l₀ t₀ (q 1)) := by
  intro i hi
  by_cases mid : 21 ≤ i.val ∧ i.val < 27
  · rw [exteriorRead k q _ i mid]
    have e : arrived k σ l₀ t₀ (q 1) i = postArgs k σ i := by
      unfold arrived supplement
      split
      · omega
      split
      · omega
      split
      · omega
      · rfl
    rw [e]
    exact six i mid
  · have h : i = 20 ∨ i = 27 ∨ i = 28 := by omega
    by_cases eq : i = 20
    · subst i
      exact .refl _
    by_cases eq' : i = 27
    · subst i
      exact tab
    have e : i = 28 := by omega
    subst i
    exact .refl _

def screenHeader {τ₀ : Slots 2 29} (paid : S.Paid slot)
    (hdr : headerOk localInputs k q (τ₀ 0)) :
    headerOk localInputs k q
      (arrived k (patch paid (slot.plug τ₀ Transit.screenMap)) l₀ t₀ (q 1)) := by
  apply headerFromSix (show Proof localInputs (.eq (τ₀ 0 27) (q 3)) from hdr 27 (by decide))
  intro i hi
  have h := hdr i (by omega)
  rw [exteriorRead k q _ i hi] at h
  have cases₀ : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 := by omega
  have e : postArgs k (patch paid (slot.plug τ₀ Transit.screenMap)) i = τ₀ 0 i := by
    rcases cases₀ with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [e]
  exact h

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode