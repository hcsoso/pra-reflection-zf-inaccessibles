import TimeTravelZF.CertificateSessionMinimumStandard
import TimeTravelZF.CertificateSessionHistoryStartPrepared

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.LaunchLog
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot.Launch (Symbols TestPlan)
open Pattern (eval Slots)
open Pattern.Standard (sat add sound)
open Template (HistoryRow)
open MinimumFold (Proposal)
variable {n m : Nat} {Δ : List (Formula 2)} {ρ : Fin 2 → Nat}
set_option maxHeartbeats 260000
set_option pp.maxSteps 130

theorem inputs {A : Signed.Formula} (ok : A.arity ≤ m) :
    sat (two m A.code) hypotheses := by
  refine add (fun _ h => nomatch h) ?_
  change scopeTest.eval (two m A.code) = 1
  exact (scopedIff _ _).mpr (Signed.formArithAt_iff.mpr ⟨A,rfl,ok⟩)

theorem runProof {L : HistoryInduction.Language} (p : Proposal L 2)
    {b : Term 2} (row : HistoryRow L Δ p.width p.context b) (valid : sat ρ Δ)
    (code : eval ρ p.code = eval ρ row.code) (goal : eval ρ b = eval ρ p.goal) :
    eval ρ p.observed = eval ρ p.expected := by
  have checked : eval ρ (Scan.read (rules L).scanner row.code) =
      eval ρ (seq p.width p.context b) := sound row.check ρ valid
  unfold Proposal.observed Proposal.expected Scan.read seq at *
  simp only [Term.unary,Pattern.Standard.app,Pattern.consEval] at checked ⊢
  rw [goal] at checked
  refine Eq.trans ?_ checked
  apply congrArg
  funext i
  exact Fin.cases code (fun j => Fin.elim0 j) i

/-- Semantic equality is used only to compare two compiled statements
    at the specified numerical input. The scanner proof is still read by
    the complete history checker. -/
theorem compare {U V : Slot 2} (K : TestPlan n) (τ : Slots 2 n)
    (a : U.arity = K.width) (b : V.arity = K.width)
    {p q : Program 3} {f g : Program 1}
    (scan : eval ρ (U.code p) = eval ρ (V.code q))
    (key : eval ρ (U.code f) = eval ρ (V.code g)) :
    eval ρ (U.form τ (K.goal p f)) = eval ρ (V.form τ (K.goal q g)) := by
  let X := Formula.eq (U.code p) (V.code q)
  let Y := Formula.eq (U.code f) (V.code g)
  have row := K.same (Ξ := [X,Y]) (U := U) (V := V) τ a b (p := p) (q := q) (f := f) (g := g)
    (.logical (.premise .zero)) (.logical (.premise (.succ .zero)))
  exact sound row ρ (add (add (fun _ h => nomatch h) key) scan)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.LaunchLog
