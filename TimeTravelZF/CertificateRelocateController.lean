import TimeTravelZF.CertificateRelocateFamily

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle.Family
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots substCons substNum replace substExtend extend)
open Parameter (Slot)
open AnswerCode.Route.Service (ρ relocate)
open ClaimCode.Path.ArithmeticRead (direct)
open Maximal (existsCode)
variable {m j : Nat} {Δ Γ : List (Formula 2)}
set_option maxHeartbeats 500000

namespace Relocated

variable {p a p' a' : Term 2}
variable {hp : ∀ u, Proof Δ (well (.unary .succ u) p)}
variable {ha : ∀ u, Proof Δ (well (.unary .succ u) a)}
variable {hp' : ∀ u, Proof Γ (well (.unary .succ u) p')}
variable {ha' : ∀ u, Proof Γ (well (.unary .succ u) a')}

theorem fixed {A : Family Δ (m+1)} {B : Family Γ (m+1)} (h : Relocated A B)
    (e : a.subst ρ = a') :
    Relocated (A.fixedTail ha) (B.fixedTail ha') := by
  intro σ
  change (bind (arrow (A.code (extend σ)) a)).subst ρ =
    bind (arrow (B.code (extend (replace ρ σ))) a')
  simp only [bind,arrow,Term.subst_binary,substCons,substNum,h (extend σ),substExtend,e]

theorem journal (e : p.subst ρ = p') (f : a.subst ρ = a') :
    Relocated (ledger hp ha) (ledger hp' ha') := by
  unfold ledger records
  apply reindex
  apply fixed (ordinary _)
  simp only [arrow,substCons,substNum,e,f]

theorem data {C E : Family Δ 29} {D F : Family Γ 29}
    (e : p.subst ρ = p') (f : a.subst ρ = a') (k : Nat)
    (credit : Relocated C D) (file : Relocated E F) :
    Relocated (controllerData hp ha k C E) (controllerData hp' ha' k D F) :=
  both (both (ordinary _) (both (ordinary _) (both (journal e f) (both credit (ordinary _)))))
    (both (both (ordinary _) (both file (ordinary _))) (ordinary _))

theorem denied {A : Family Δ 29} {B : Family Γ 29}
    (h : Relocated A B) (k : Nat) :
    Relocated (A.extension k).deny (B.extension k).deny :=
  arrowCode (existential (both (ordinary _) (both (ordinary _)
    (reindex (existential (substitute h (Layout.pattern k))) skipOld)))) (ordinary _)

end Relocated
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle.Family