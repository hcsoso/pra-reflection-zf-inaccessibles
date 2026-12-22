import TimeTravelZF.CertificateSessionHistoryStartEvaluation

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

variable {L : HistoryInduction.Language} {a b w g x y : Term 2}

def reads (ρ : Fin 2 → Nat) (L : HistoryInduction.Language) (w g a x : Term 2) :=
  eval ρ (Scan.read (rules L).scanner x) = eval ρ (seq w g a)

theorem reads.ofRow (h : HistoryRow L Δ w g a) (valid : sat ρ Δ) :
    reads ρ L w g a h.code :=
  sound h.check ρ valid

theorem reads.apply (major : reads ρ L w g (arrow a b) x) (minor : reads ρ L w g a y) :
    reads ρ L w g b (Scan.MP.code a x y) := by
  let le := (rules L).ok x w g (arrow a b)
  let ri := (rules L).ok y w g a
  let Γ := [le,ri]
  let p : HistoryRow L Γ w g (arrow a b) := ⟨x,.logical (.premise .zero)⟩
  let q : HistoryRow L Γ w g a := ⟨y,.logical (.premise (.succ .zero))⟩
  have h : sat ρ Γ := add (add (fun _ r => nomatch r) (A := ri) minor) (A := le) major
  exact reads.ofRow (p.apply q) h

theorem reads.shift (row : reads ρ L w g a x) (code : eval ρ y = eval ρ x)
    (goal : eval ρ a = eval ρ b) : reads ρ L w g b y := by
  unfold reads Scan.read seq at *
  simp only [Term.unary,Pattern.Standard.app,Pattern.consEval] at row ⊢
  rw [goal] at row
  refine Eq.trans ?_ row
  apply congrArg
  funext i
  exact Fin.cases code (fun j => Fin.elim0 j) i

theorem reads.accepts (p : Proposal L 2) (row : reads ρ L p.width p.context a x)
    (code : eval ρ p.code = eval ρ x) (goal : eval ρ a = eval ρ p.goal) :
    eval ρ p.observed = eval ρ p.expected :=
  row.shift code goal

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.LaunchLog
