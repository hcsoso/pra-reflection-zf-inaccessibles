import TimeTravelZF.CertificateDestinationTrialCase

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

/-- Commutation with the fixed substitution into the service context.
Only the compiled formula code is compared. -/
def Relocated (A : Family Δ m) (B : Family Γ m) : Prop :=
  ∀ σ : Slots 2 m, (A.code σ).subst ρ = B.code (replace ρ σ)

namespace Relocated
variable {A C : Family Δ m} {B D : Family Γ m}

theorem ordinary (φ : Formula m) :
    Relocated (plain (Δ := Δ) φ) (plain (Δ := Γ) φ) :=
  fun σ => Pattern.substForm ρ σ φ

theorem symbol {S T : Slot 2} (ok : S.Good Δ) (ok' : T.Good Γ)
    (eq : T = relocate S) (φ : Formula m) :
    Relocated (marked ok φ) (marked ok' φ) := by
  subst T
  exact fun σ => AnswerCode.Route.Service.subForm S σ φ

theorem both (h : Relocated A B) (r : Relocated C D) :
    Relocated (A.pair C) (B.pair D) := by
  intro σ
  change (Assembly.conj (A.code σ) (C.code σ)).subst ρ =
    Assembly.conj (B.code (replace ρ σ)) (D.code (replace ρ σ))
  simp only [Assembly.conj,substCons,substNum,h σ,r σ]

theorem arrowCode (h : Relocated A B) (r : Relocated C D) :
    Relocated (A.imply C) (B.imply D) := by
  intro σ
  change (arrow (A.code σ) (C.code σ)).subst ρ =
    arrow (B.code (replace ρ σ)) (D.code (replace ρ σ))
  simp only [arrow,substCons,substNum,h σ,r σ]

theorem existential {E : Family Δ (m+1)} {F : Family Γ (m+1)} (h : Relocated E F) :
    Relocated E.someValue F.someValue := by
  intro σ
  change (existsCode (E.code (extend σ))).subst ρ =
    existsCode (F.code (extend (replace ρ σ)))
  simp only [existsCode,substCons,substNum,h (extend σ),substExtend]

theorem reindex (h : Relocated A B) (f : Fin m → Fin j) :
    Relocated (A.select f) (B.select f) := fun σ => h (fun d i => σ d (f i))

theorem substitute (h : Relocated A B) (f : Fin m → Term j) :
    Relocated (A.along f) (B.along f) := by
  intro σ
  have e : replace ρ (Pattern.plug σ f) = Pattern.plug (replace ρ σ) f := by
    funext d i
    exact Pattern.substExpr ρ (σ d) (f i)
  change (A.code (Pattern.plug σ f)).subst ρ = B.code _
  rw [h _,e]

theorem instantiate (h : Relocated A B) (xs : Fin m → Term 2) :
    (A.atArgs xs).subst ρ = B.atArgs (fun i => (xs i).subst ρ) := by
  unfold atArgs
  rw [h _,PathFold.Packed.Rename.subDirect]

end Relocated
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle.Family