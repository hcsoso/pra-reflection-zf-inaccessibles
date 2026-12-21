import TimeTravelZF.CertificateDestinationTests

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}

namespace Family


def slice (xs ys : Fin m → Term n) (d : Nat) (i : Fin m) :=
  if i.val < d then ys i else xs i

def focus (i j : Fin m) : Fin (m+1) := if j = i then 0 else j.succ

theorem focusBefore (xs ys : Fin m → Term n) (i : Fin m) :
    (fun j => front (xs i) (slice xs ys i.val) (focus i j)) = slice xs ys i.val := by
  funext j
  by_cases e : j = i
  · subst j
    simp [focus,front,slice]
  · simp [focus,e,front]

theorem focusAfter (xs ys : Fin m → Term n) (i : Fin m) :
    (fun j => front (ys i) (slice xs ys i.val) (focus i j)) = slice xs ys (i.val+1) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [focus,front,slice]
  · have ne : j.val ≠ i.val := fun h => e (Fin.ext h)
    have iff : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [focus,e,front,slice,iff]

/-- Replace the arguments inside the object calculus. The temporary
first variable represents just the one occurrence being replaced. -/
def rewriteArguments (A : Family Δ m) (ctx : Proof Δ (envOk w g))
    (v : ∀ i, Proof Δ (expression w (xs i))) (u : ∀ i, Proof Δ (expression w (ys i)))
    (e : ∀ i, HistoryRow L Δ w g (equals (xs i) (ys i)))
    (h : HistoryRow L Δ w g (A.atArgs xs)) :
    HistoryRow L Δ w g (A.atArgs ys) := by
  have stage (d : Nat) (le : d ≤ m) : HistoryRow L Δ w g (A.atArgs (slice xs ys d)) := by
    induction d with
    | zero =>
      rw [show slice xs ys 0 = xs by funext i; simp [slice]]
      exact h
    | succ d ih =>
      let i : Fin m := ⟨d,le⟩
      have ok (j) : Proof Δ (expression w (slice xs ys i.val j)) := by
        unfold slice
        split
        · exact u j
        · exact v j
      have p : HistoryRow L Δ w g ((A.select (focus i)).atArgs (front (xs i) (slice xs ys i.val))) := by
        rw [selectAt,focusBefore]
        exact ih (Nat.le_of_succ_le le)
      have q := (A.select (focus i)).transportHistory ctx ok (v i) (u i) (e i) p
      rw [selectAt,focusAfter] at q
      exact q
  have r := stage m (Nat.le_refl _)
  rw [show slice xs ys m = ys by funext i; simp [slice,i.isLt]] at r
  exact r

end Family
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle