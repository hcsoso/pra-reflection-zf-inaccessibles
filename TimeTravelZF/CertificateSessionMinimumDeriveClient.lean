import TimeTravelZF.CertificateSessionMinimumDeriveSupply
import TimeTravelZF.CertificateSessionMinimumDerivePolicy
import TimeTravelZF.CertificateSessionMinimumDeriveRoute
import TimeTravelZF.CertificateSessionMinimumDeriveState

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Pattern (extend)
variable {n : Nat} {x : Slot 2 → Term n}

def lifted (a : Item x) : Item (fun S => (x S).rename Fin.succ) := by
  refine a.map ?_
  intro S T _ eq σ
  let τ : Fin n → Term 2 := fun i => σ i.succ
  have same (U : Slot 2) (t : Term n) :
      U.expr σ (t.rename Fin.succ) = U.expr τ t := by
    induction t with
    | var => rfl
    | app f xs ih => simp only [Term.rename,Slot.expr,ih]
  exact (same S _).trans ((eq τ).trans (same T _).symm)

def spare (j : Nat) (S : Slot 2) :=
  if h : j < S.arity then S.auxiliary ⟨j,h⟩ else Program.zero 3

def spareHead (j : Nat) (lt : j < 2) : Head (spare j) := by
  refine (size j).map ?_
  intro S T h wide
  unfold spare
  rw [dite_eq_left wide]
  exact h.aux _ lt

def single (j : Nat) (S : Slot 2) :=
  if h : j < S.arity then unaryMark (.proj (⟨j,h⟩ : Fin S.arity)) else Program.zero 1

def singleHead (j : Nat) (lt : j < 4) : Head (single j) := by
  refine (size j).map ?_
  intro S T h wide
  unfold single
  rw [dite_eq_left wide]
  exact h.unary _ (show j + 1 < 5 by omega)

def baseHead : Head (fun S => unaryMark (.zero S.arity)) :=
  ⟨0,fun h _ => h.unary _ (by decide : 0 < 5)⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared