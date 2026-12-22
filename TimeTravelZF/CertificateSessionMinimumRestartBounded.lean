import TimeTravelZF.CertificateSessionMinimumCandidate

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Candidate
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
set_option maxHeartbeats 220000
set_option pp.maxSteps 180

variable (P : Scheme)

def scanner := course (Scan.step (rules P.language).scanner)
def goalCode := Test.term (expected P (.var (n := 2) 0) (.var 1))

def acceptsCode (x p r : Nat) :=
  (scanner P).eval (Fin.cases r Fin.elim0) = (goalCode P).eval (two x p)

theorem readEval (g : Program 1) (R : Program 2) (x p : Nat) :
    Pattern.eval (two x p) (.unary g (.binary R (.var 0) (.var 1))) =
      g.eval (Fin.cases (R.eval (two x p)) Fin.elim0) := rfl

theorem acceptsIff (R : Program 2) (x p : Nat) :
    (check P R).eval (two x p) = 1 ↔ acceptsCode P x p (R.eval (two x p)) :=
  by
    rw [checkIff,observed,Scan.read,readEval]
    exact Iff.rfl

namespace Bounded

def trial : Program 4 :=
  equalP ((scanner P).apply₁ (.proj 0)) ((goalCode P).apply₂ (.proj 2) (.proj 3))

def update := ifOne (trial P) (.proj 0) (.proj 1)
def scan : Program 3 := .recNat (.zero 2) (update P)
def search (bound : Program 2) := (scan P).apply₃ (Program.succ.apply₁ bound) (.proj 0) (.proj 1)

def args (j last x p : Nat) : Fin 4 → Nat := Fin.cases j (three last x p)

theorem trialIff (j last x p : Nat) :
    (trial P).eval (args j last x p) = 1 ↔ acceptsCode P x p j :=
  by
    rw [trial, eval_equalP, app₁, app₂]
    rfl

theorem recStep (u : Program 4) (n x p : Nat) :
    (Program.recNat (.zero 2) u).eval (three n.succ x p) =
    u.eval (args n ((Program.recNat (.zero 2) u).eval (three n x p)) x p) := rfl

theorem advance (n x p : Nat) :
    (scan P).eval (three n.succ x p) =
      (update P).eval (args n ((scan P).eval (three n x p)) x p) := recStep (update P) n x p

theorem found (x p r n : Nat) (h : acceptsCode P x p r) (lt : r < n) :
    acceptsCode P x p ((scan P).eval (three n x p)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [advance, update, eval_ifOne]
    split
    · rename_i yes
      exact (trialIff P n ((scan P).eval (three n x p)) x p).mp yes
    · rename_i no
      have ne : r ≠ n := fun e => no ((trialIff P n ((scan P).eval (three n x p)) x p).mpr (e ▸ h))
      exact ih (by omega)

theorem searchEval (b : Program 2) (s : Program 3) (x p : Nat) :
    (s.apply₃ (Program.succ.apply₁ b) (.proj 0) (.proj 1)).eval (two x p) =
    s.eval (three (b.eval (two x p)).succ x p) := rfl

theorem checked (bound : Program 2) (x p r : Nat)
    (h : acceptsCode P x p r) (le : r ≤ bound.eval (two x p)) :
    (check P (search P bound)).eval (two x p) = 1 :=
  by
    rw [acceptsIff,search,searchEval]
    exact found P x p r (bound.eval (two x p)).succ h (Nat.lt_succ_of_le le)

/-- A single bound suffices even when the supplied proof program depends
    on the individual entry and the common parameter. -/
theorem uniform (bound : Program 2) (Γ : Ctx) (p : Nat)
    (witness : ∀ A ∈ Γ, ∃ R : Program 2,
      (check P R).eval (two (formulaCode A) p) = 1 ∧
      R.eval (two (formulaCode A) p) ≤ bound.eval (two (formulaCode A) p)) :
    (Filter.allowed base (check P (search P bound))).eval (two (AddressCode.ctxCode Γ) p) = 1 := by
  apply allValid
  intro A mem
  obtain ⟨R,h,b⟩ := witness A mem
  exact checked P bound _ p _ ((acceptsIff P R _ _).mp h) b

end Bounded
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Candidate
