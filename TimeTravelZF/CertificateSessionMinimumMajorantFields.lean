import TimeTravelZF.CertificateSessionMinimumMajorantOperations
import TimeTravelZF.CertificateSessionMinimumMajorantExchange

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

namespace Paid
open TreeScan.Travel
variable {x y z : Aux.F → Term m}

theorem unpack (lt : Slot.formulaPeak Procedure.fieldSchema < d)
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (pair (y A) (z A)))}
    (h : Paid p) :
    Paid (Γ := Γ) (X := fun A => .conj (.eq (fst (x A)) (y A)) (.eq (snd (x A)) (z A)))
      (fun A => Procedure.unpack lt (p A)) := by
  let t := fun A => (Fin.cases (x A) (Fin.cases (y A) (Fin.cases (z A) Fin.elim0)) : Fin 3 → Term m)
  have e (A : Aux.F) : Procedure.fieldSchema.subst (t A) = Procedure.fields (x A) (y A) (z A) := by
    simp only [Procedure.fieldSchema,Procedure.fields,Formula.subst,TreeScan.Travel.pair,fst,snd,Term.subst_binary,
      Term.subst_unary,Term.subst,t,Fin.cases_zero]
    rfl
  have l := h.ends.2
  change Below (fun A => node 1 (node 2 (node (program pairCode)
    (node (term (y A)) (node (term (z A)) 0))))) at l
  have v := l.second.second.second
  have u := fixedLaw t Procedure.fieldProof lt h.ctx
    (Fin.cases h.ends.1 (Fin.cases v.first (Fin.cases v.second.first (fun i => Fin.elim0 i))))
  unfold Procedure.unpack
  refine impElim ?_ h
  exact across e u _

theorem first (lt : Slot.formulaPeak Procedure.fieldSchema < d)
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (pair (y A) (z A)))}
    (h : Paid p) :
    Paid (Γ := Γ) (X := fun A => .eq (fst (x A)) (y A))
      (fun A => Procedure.first lt (p A)) :=
  (unpack lt h).conjLeft

theorem second (lt : Slot.formulaPeak Procedure.fieldSchema < d)
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (pair (y A) (z A)))}
    (h : Paid p) :
    Paid (Γ := Γ) (X := fun A => .eq (snd (x A)) (z A))
      (fun A => Procedure.second lt (p A)) :=
  (unpack lt h).conjRight

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
