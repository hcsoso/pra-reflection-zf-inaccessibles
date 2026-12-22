import TimeTravelZF.CertificateSessionMinimumSeedProposalStandard
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic Dynamic.Session
variable {n m : Nat} {S T : Slot 2}
variable {A B : Slot 2 → Formula n}
set_option maxHeartbeats 560000
set_option maxRecDepth 6500
set_option pp.maxSteps 160

open Inaccessible.Deduction.Permanent.Merge.Reserve
open Dynamic.Session.PhysicalLaunch
variable (k : Nat) (p labels base aux y z : Term n) (src : History.Row n)

def startWidth :=
  (start k (parts k) p labels (PhysicalSource.input p labels base aux src) y src).width
def backWidth :=
  (returning k (parts k) p labels (PhysicalSource.input p labels base aux src) y z src).width

theorem agreeOn {L : Session → List (Formula (n+2))} {D : Session} (h : Slot.Shared S T)
    (fit : Rows (fun U => L (realize k (parts k) U))) (le : fit.width ≤ S.arity)
    (eq : realize k (parts k) S = D) (σ : Slots 2 (n+2)) (g : Term 2) :
    S.language.stack σ g (L D) = T.language.stack σ g (L D) := by
  rw [← eq]
  exact fit.fits h le σ g

theorem startEq {D : Session} (h : Slot.Shared S T)
    (le : startWidth k p labels base aux y src ≤ S.arity)
    (eq : realize k (parts k) S = D) (σ : Slots 2 (n+2)) (g : Term 2) :
    let Δ := PhysicalSource.start D p labels base aux y src
    S.language.stack σ g Δ = T.language.stack σ g Δ :=
  agreeOn k (L := fun W => PhysicalSource.start W p labels base aux y src) h
    (start k (parts k) p labels (PhysicalSource.input p labels base aux src) y src) le eq σ g

theorem backEq {D : Session} (h : Slot.Shared S T)
    (le : backWidth k p labels base aux y z src ≤ S.arity)
    (eq : realize k (parts k) S = D) (σ : Slots 2 (n+2)) (g : Term 2) :
    let Δ := PhysicalSource.returning D p labels base aux y z src
    S.language.stack σ g Δ = T.language.stack σ g Δ :=
  agreeOn k (L := fun W => PhysicalSource.returning W p labels base aux y z src) h
    (returning k (parts k) p labels (PhysicalSource.input p labels base aux src) y z src) le eq σ g

theorem shares (S : Slot 2) (a b c : Term 2) : Slot.Shared (Switch.Mount.put S a b c) S := by
  refine ⟨rfl,?_,fun _ _ _ => rfl,fun _ _ => rfl⟩
  intro i lt
  simp only [Switch.Mount.put, if_neg (show i ≠ 10 by omega),if_neg (show i ≠ 11 by omega),
    if_neg (show i ≠ 12 by omega)]


end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared.Visible
