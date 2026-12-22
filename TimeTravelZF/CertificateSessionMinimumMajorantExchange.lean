import TimeTravelZF.CertificateSessionMinimumMajorantPaid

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

/-- Transporting the statement of a procedure leaves its emitted code unchanged. -/
theorem across {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (X A)}
    (e : ∀ A, X A = Y A) (h : Paid (Γ := Γ) (X := X) p)
    (q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (X A) =
      Procedure (readSlot m d parameter) (Γ A) (Y A)) :
    Paid (Γ := Γ) (X := Y) (fun A => (q A).mp (p A)) := by
  cases funext e
  exact h

theorem backAcross {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (Y A)}
    (e : ∀ A, X A = Y A) (h : Paid (Γ := Γ) (X := Y) p)
    (q : ∀ A, Procedure (readSlot m d parameter) (Γ A) (X A) =
      Procedure (readSlot m d parameter) (Γ A) (Y A)) :
    Paid (Γ := Γ) (X := X) (fun A => (q A).mpr (p A)) := by
  cases funext e
  exact h

def replacement (Γ : List (Formula m)) (X : Formula (m+1)) (x y : Term m) :
    ArithmeticRow Γ (.imp (.eq x y) (.imp (X.instantiate x) (X.instantiate y))) :=
  ⟨.impIntro (.impIntro (.replace X (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))), fun _ _ => ⟨trivial,trivial⟩⟩

theorem priceReplace {V : Aux.F → Formula (m+1)}
    (ctx : Below (fun A => context (Γ A)))
    (eq : Below (fun A => formula (.eq (x A) (y A))))
    (src : Below (fun A => formula ((V A).instantiate (x A))))
    (dst : Below (fun A => formula ((V A).instantiate (y A))))
    (form : Below (fun A => formula (V A))) :
    Below (fun A => arithmetic (replacement (Γ A) (V A) (x A) (y A)).raw) := by
  have one := eq.cons ctx
  have two := src.cons one
  exact Below.annotate ctx (eq.arrow (src.arrow dst)) 1
    (Below.annotate one (src.arrow dst) 1
      (Below.annotate two dst 14 (form.join
        ((Below.annotate two eq 0 (.constant 1)).join (Below.annotate two src 0 (.constant 0))))))

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
