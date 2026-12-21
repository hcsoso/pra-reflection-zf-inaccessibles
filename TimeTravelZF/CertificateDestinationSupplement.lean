import TimeTravelZF.CertificateDestinationPost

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

def supplement (xs : Fin 29 → Term 2) (l t p : Term 2) (i : Fin 29) :=
  if i = 17 then l else if i = 18 then t else if i = 20 then p else xs i

def live (i : Fin 29) : Fin 29 :=
  if i = 17 ∨ i = 18 ∨ i = 20 then 0 else i

theorem liveReady (k : Nat) :
    (FamilyCode.ready k).subst (fun i => .var (live i)) = FamilyCode.ready k := by
  unfold FamilyCode.ready FamilyCode.fixed Layout.scheme
  simp only [subL,Provenance.Full.subScheme,Term.subst]
  rfl

theorem liveGrade (k : Nat) :
    (FamilyCode.grade k).subst (fun i => .var (live i)) = FamilyCode.grade k := by
  unfold FamilyCode.grade FamilyCode.fixed Layout.scheme
  simp only [subL,subR,Provenance.Full.subScheme,Term.subst]
  rfl

variable {xs : Fin 29 → Term 2} {l₀ t₀ p₀ w₀ g₀ : Term 2} {Ξ : List (Formula 2)}
def supplementOk (v : ∀ j, Proof Ξ (expression w₀ (xs j)))
    (hl : Proof Ξ (expression w₀ l₀)) (ht : Proof Ξ (expression w₀ t₀))
    (hp : Proof Ξ (expression w₀ p₀)) :
    ∀ j, Proof Ξ (expression w₀ (supplement xs l₀ t₀ p₀ j)) := by
  intro j
  unfold supplement
  split
  · exact hl
  split
  · exact ht
  split
  · exact hp
  exact v j

def supplementFact (A : Formula 29) (eq : A.subst (fun i => .var (live i)) = A)
    (v : ∀ j, Proof Ξ (expression w₀ (xs j)))
    (hl : Proof Ξ (expression w₀ l₀)) (ht : Proof Ξ (expression w₀ t₀))
    (hp : Proof Ξ (expression w₀ p₀))
    (h : Row Ξ w₀ g₀ (Pattern.form (canonical xs) A)) :
    Row Ξ w₀ g₀ (Pattern.form (canonical (supplement xs l₀ t₀ p₀)) A) := by
  have lhs := Template.Alignment.specializePlain (directValid v) (fun i => Term.var (live i)) A
  have rhs := Template.Alignment.specializePlain (directValid (supplementOk v hl ht hp))
    (fun i => Term.var (live i)) A
  rw [eq] at lhs rhs
  have same : (fun i => supplement xs l₀ t₀ p₀ (live i)) = fun i => xs (live i) := by
    funext i
    unfold live
    split
    · rfl
    · unfold supplement
      split
      · omega
      split
      · omega
      split
      · omega
      · rfl
  change Proof Ξ (.eq _ (Pattern.form (canonical (fun i => supplement xs l₀ t₀ p₀ (live i))) A)) at rhs
  rw [same] at rhs
  exact h.cast (lhs.eqTrans rhs.symmEq)

end Issued
end Trip
end Site
end Service
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode