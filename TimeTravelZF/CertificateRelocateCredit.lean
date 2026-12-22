import TimeTravelZF.CertificateRelocateController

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

open Template (pairMove)
variable {p a : Term 2}
variable {hp : ∀ u, Proof Δ (well (.unary .succ u) p)}
variable {ha : ∀ u, Proof Δ (well (.unary .succ u) a)}

def changeCredit (k : Nat) (C D F : Family Δ 29)
    (agree : ∀ σ, Proof Δ (.eq (C.code σ) (D.code σ))) (σ : Slots 2 4) :
    Proof Δ (.eq ((((controllerData hp ha k C F).extension k).deny).code σ)
      ((((controllerData hp ha k D F).extension k).deny).code σ)) := by
  let vs : Slots 2 4 := fun d i => extend σ d (skipOld i)
  let v := Pattern.plug (extend vs) (Layout.pattern k)
  let same := agree v
  let g : Proof Δ (.eq ((controllerData hp ha k C F).code v)
      ((controllerData hp ha k D F).code v)) :=
    pairMove 2 (pairMove 2 (.refl _) (pairMove 2 (.refl _) (pairMove 2 (.refl _)
      (pairMove 2 same (.refl _))))) (.refl _)
  exact pairMove 3 (mapTwo .nodeCode (.refl _) (pairMove 2 (.refl _)
    (pairMove 2 (.refl _) (mapTwo .nodeCode (.refl _) g)))) (.refl _)

end TimeTravelZF.Arithmetic.Certificate.Template.Bundle.Family