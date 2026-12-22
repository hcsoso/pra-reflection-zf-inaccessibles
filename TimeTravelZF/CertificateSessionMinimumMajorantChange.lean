import TimeTravelZF.CertificateSessionMinimumMajorantExchange
import TimeTravelZF.CertificateSessionMinimumMajorantRules

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260

open Pattern (eval)
open MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (good readSlot)
variable {d : Nat} {Γ : Aux.F → List (Formula m)} {X Y : Aux.F → Formula m}

open Scan Assembly

namespace Paid


variable {x y : Aux.F → Term m}
open Slot.Replacement (prefixArgs)
variable {f g : Aux.F → Fin k → Term m}
variable {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (y A))}

theorem changeAt (gt : 3 < d) (V : Aux.F → Formula (m+1))
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) ((V A).instantiate (x A))}
    (hp : Paid (Γ := Γ) (X := fun A => .eq (x A) (y A)) p)
    (hq : Paid (Γ := Γ) (X := fun A => (V A).instantiate (x A)) q)
    (form : Below (fun A => formula (V A)))
    (dst : Below (fun A => formula ((V A).instantiate (y A)))) :
    Paid (Γ := Γ) (X := fun A => (V A).instantiate (y A))
      (fun A => Procedure.changeAt gt (V A) (p A) (q A)) := by
  have law := small (p := fun A => replacement (Γ A) (V A) (x A) (y A)) gt
    (priceReplace hp.ctx hp.form hq.form dst form)
  exact (law.impElim hp).impElim hq

abbrev Changes (e : ∀ A i, Procedure (readSlot m d parameter) (Γ A) (.eq (f A i) (g A i))) :=
  ∀ i, Paid (Γ := Γ) (X := fun A => .eq (f A i) (g A i)) (fun A => e A i)

variable {e : ∀ A i, Procedure (readSlot m d parameter) (Γ A) (.eq (f A i) (g A i))}

theorem consEq (hp : Paid (Γ := Γ) (X := fun A => .eq (x A) (y A)) p)
    (he : Changes (f := f) (g := g) e) :
    Changes (f := fun A => Fin.cases (x A) (f A)) (g := fun A => Fin.cases (y A) (g A))
      (fun A => Procedure.consEq (p A) (e A)) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hp
  | succ j => exact he j

theorem prefixSmall (he : Changes (f := f) (g := g) e) (j : Nat) (i : Fin k) :
    Small (fun A => prefixArgs (f A) (g A) j i) := by
  have h : Below (fun A => node 1 (node (term (f A i)) (term (g A i)))) := (he i).form
  by_cases b : i.val < j
  · simp only [prefixArgs,b,↓reduceIte]
    exact h.second.second
  · simp only [prefixArgs,b,↓reduceIte]
    exact h.second.first

theorem holeSmall (V : Formula k) (he : Changes (f := f) (g := g) e) (i : Fin k) :
    Below (fun A => formula (Procedure.hole V (f A) (g A) i)) := by
  apply Der.formSub V
  intro j
  by_cases b : j = i
  · simp only [b,↓reduceIte]
    exact .constant _
  · simp only [b,↓reduceIte]
    exact (prefixSmall he i.val j).liftTerm

theorem postSmall (V : Formula k) (he : Changes (f := f) (g := g) e) (i : Fin k) :
    Below (fun A => formula ((Procedure.hole V (f A) (g A) i).instantiate (g A i))) := by
  simp only [Procedure.post]
  exact Der.formSub V (prefixSmall he (i.val+1))


/-- One substitution at a time, preserving the actual staged proof used by
    Procedure.transport, including the changes of formula by definitional casts. -/
def phase {S : Slot 2} {Ξ : List (Formula m)} (V : Formula k) {s t : Fin k → Term m}
    (gt : 3 < S.arity) (eq : ∀ i, Procedure S Ξ (.eq (s i) (t i)))
    (q : Procedure S Ξ (V.subst s)) (j : Nat) (hj : j ≤ k) :
    Procedure S Ξ (V.subst (prefixArgs s t j)) := by
  induction j with
  | zero =>
    rw [show prefixArgs s t 0 = s by funext i; simp [prefixArgs]]
    exact q
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    have a : Procedure S Ξ ((Procedure.hole V s t i).instantiate (s i)) := by
      rw [Procedure.pre]
      exact ih (Nat.le_of_succ_le hj)
    have b := Procedure.changeAt gt (Procedure.hole V s t i) (eq i) a
    rw [Procedure.post] at b
    exact b

theorem phasePaid (gt : 3 < d) (V : Formula k)
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (V.subst (f A))}
    (he : Changes (f := f) (g := g) e)
    (hq : Paid (Γ := Γ) (X := fun A => V.subst (f A)) q) (j : Nat) (hj : j ≤ k) :
    Paid (Γ := Γ) (X := fun A => V.subst (prefixArgs (f A) (g A) j))
      (fun A => phase V gt (e A) (q A) j hj) := by
  induction j with
  | zero =>
    have z (A : Aux.F) : V.subst (prefixArgs (f A) (g A) 0) = V.subst (f A) := by
      rw [show prefixArgs (f A) (g A) 0 = f A by funext i; simp [prefixArgs]]
    exact backAcross z hq (fun A => congrArg (Procedure _ (Γ A)) (z A))
  | succ j ih =>
    let i : Fin k := ⟨j,hj⟩
    let pre := fun A => Procedure.pre V (f A) (g A) i
    let post := fun A => Procedure.post V (f A) (g A) i
    let H := fun A => Procedure.hole V (f A) (g A) i
    have a := backAcross pre (ih (Nat.le_of_succ_le hj))
      (fun A => congrArg (Procedure _ (Γ A)) (pre A))
    have b := changeAt gt H (he i) a (holeSmall V he i) (postSmall V he i)
    exact across post b (fun A => congrArg (Procedure _ (Γ A)) (post A))

theorem transport (gt : 3 < d) (V : Formula k)
    {q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (V.subst (f A))}
    (he : Changes (f := f) (g := g) e)
    (hq : Paid (Γ := Γ) (X := fun A => V.subst (f A)) q) :
    Paid (Γ := Γ) (X := fun A => V.subst (g A))
      (fun A => Procedure.transport V gt (e A) (q A)) := by
  have last (A : Aux.F) : V.subst (prefixArgs (f A) (g A) k) = V.subst (g A) := by
    rw [show prefixArgs (f A) (g A) k = g A by funext i; simp [prefixArgs,i.isLt]]
  exact across last (phasePaid gt V he hq k (Nat.le_refl _))
    (fun A => congrArg (Procedure _ (Γ A)) (last A))

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
