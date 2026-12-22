import TimeTravelZF.CertificateRecoverHistory
import TimeTravelZF.CertificateRootGuard
import TimeTravelZF.CheckCompile

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program Stopping Coding PRLogic PRA Scan Assembly HistoryInduction
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Template (HistoryRow)
variable {n : Nat} {Δ : List (Formula n)} {L : Language}

/-- A proposed proof is tested against the exact sequent for its own
    catalogue. Failure selects the empty catalogue and its separate proof. -/
structure Proposal (L : Language) (n : Nat) where
  input : Term n
  code : Term n
  width : Term n
  context : Term n
  goal : Term n

namespace Proposal
variable (p : Proposal L n)
def observed := Scan.read (rules L).scanner p.code
def expected := seq p.width p.context p.goal
def test := Term.binary (equalP (.proj 0) (.proj 1)) p.observed p.expected
def selected := RootCode.guardTerm p.test p.input .zero
def choose (fallback : Term n) := RootCode.guardTerm p.test p.code fallback

def take (h : Proof Δ (.eq p.test .one)) : HistoryRow L Δ p.width p.context p.goal :=
  ⟨p.code, (Test.equality (Fin.cases p.observed (Fin.cases p.expected Fin.elim0) : Fin 2 → Term n)
    (.var 0) (.var 1)).take h⟩

def success (h : Proof Δ (.eq p.test .one)) : Proof Δ (.eq p.selected p.input) :=
  RootCode.yes _ _ h

def failure (h : Proof Δ (Formula.eq p.test .one).neg) : Proof Δ (.eq p.selected .zero) :=
  RootCode.no _ _ h

/-- The conclusion uses a single width, context and goal. The transports
    must account for every occurrence of the selected catalogue. -/
def certify {w g a : Term n}
    (yes : let Γ := Formula.eq p.test .one :: Δ
           Proof Γ (.eq p.selected p.input) →
           Proof Γ (.eq p.expected (seq w g a)))
    (no : let Γ := (Formula.eq p.test .one).neg :: Δ
          Proof Γ (.eq p.selected .zero) → HistoryRow L Γ w g a) :
    HistoryRow L Δ w g a := by
  let B := Formula.eq p.test .one
  let alt := no (p.failure (.logical (.premise .zero)))
  refine ⟨p.choose alt.code, TreeScan.Orient.split B ?_ ?_⟩
  · have h : Proof (B :: Δ) B := .logical (.premise .zero)
    have e := RootCode.yes p.code alt.code h
    exact (mapOne (course (Scan.step (rules L).scanner)) e).eqTrans
      ((p.take h).check.eqTrans (yes (p.success h)))
  · have h : Proof (B.neg :: Δ) B.neg := .logical (.premise .zero)
    exact (mapOne (course (Scan.step (rules L).scanner)) (RootCode.no p.code alt.code h)).eqTrans alt.check

theorem accepted {ρ : Fin n → Nat}
    (h : Pattern.eval ρ p.observed = Pattern.eval ρ p.expected) :
    Pattern.eval ρ p.test = 1 := by
  change (equalP (.proj 0) (.proj 1)).eval (two (Pattern.eval ρ p.observed) (Pattern.eval ρ p.expected)) = _
  rw [eval_equalP]
  exact h

theorem preserved {ρ : Fin n → Nat} (fallback : Term n)
    (h : Pattern.eval ρ p.observed = Pattern.eval ρ p.expected) :
    Pattern.eval ρ p.selected = Pattern.eval ρ p.input ∧
    Pattern.eval ρ (p.choose fallback) = Pattern.eval ρ p.code :=
  ⟨RootCode.guarded ρ _ _ (p.accepted h), RootCode.guarded ρ _ _ (p.accepted h)⟩

end Proposal
end TimeTravelZF.Arithmetic.Certificate.MinimumFold
