import TimeTravelZF.CertificateDestinationSupplement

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

variable {l₀ t₀ p₀ : Term 2}

def Resources.postValid (res : Resources S k σ) :
    ∀ j, Proof localInputs (expression (layer B) (postArgs k σ j)) :=
  fun j => Pattern.exprProof (σ 0) (res.valid.valid 0) (post k j)

def arrived (k : Nat) (σ : Slots 2 26) (l t p : Term 2) :=
  supplement (postArgs k σ) l t p

def Resources.arrivedOk (res : Resources S k σ)
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (hp : Proof localInputs (expression (layer B) p₀)) :
    ∀ j, Proof localInputs (expression (layer B) (arrived k σ l₀ t₀ p₀ j)) :=
  supplementOk res.postValid hl ht hp

open Template.Bundle (Family)
theorem triple (τ : Slots 2 29) (A C D : Formula 29) :
    Pattern.form τ (A.conj (C.conj D)) =
      Assembly.conj (Pattern.form τ A) (Assembly.conj (Pattern.form τ C) (Pattern.form τ D)) := by
  simp only [Pattern.form]

def Resources.fixedFacts (res : Resources S k σ)
    (hl : Proof localInputs (expression (layer B) l₀))
    (ht : Proof localInputs (expression (layer B) t₀))
    (hp : Proof localInputs (expression (layer B) p₀)) :
    let u := arrived k σ l₀ t₀ p₀
    S.fact (Pattern.form (canonical u) (FamilyCode.physical k)) →
    HistoryRow L localInputs (layer B) (S.inside.tail 0) ((Admission.Verify.Issue.Journal.Return.Spec.staticData (Ξ := localInputs) k).atArgs u) := by
  intro u phys
  let r := res.postFacts
  let a := supplementFact _ (liveReady k) res.postValid hl ht hp r.1
  let b := supplementFact _ (liveGrade k) res.postValid hl ht hp r.2
  let v := (directValid (res.arrivedOk hl ht hp)).valid
  let ctx := S.inside.valid 0
  let ra := Pattern.formProof v (FamilyCode.ready k)
  let rb := Pattern.formProof v (FamilyCode.grade k)
  let rc := Pattern.formProof v (FamilyCode.physical k)
  let bc := ((ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied.pairLaw ctx rb rc).history L |>.apply (b.history L)).apply (Row.history phys L)
  let all := ((ClaimCode.Path.ArithmeticRead.Logic.Machine.Denied.pairLaw ctx ra (andOk rb rc)).history L |>.apply (a.history L)).apply bc
  change HistoryRow L localInputs (layer B) (S.inside.tail 0) (Pattern.form (canonical u) (Template.Bundle.Destination.fixedPart k))
  unfold Template.Bundle.Destination.fixedPart
  rw [triple]
  exact all

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode