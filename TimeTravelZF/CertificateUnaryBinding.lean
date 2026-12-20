import TimeTravelZF.CertificateUnaryChannels

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter.Slot (Ports)
variable (z : Fields) (k d : Nat) (P : Ports)

/-- Bind the price and admission channels without changing any of the
three ternary controller programs. -/
def bind : Ports :=
  { P with unary := fun | 0 => Layout.symbol k | 1 => z.admission | 2 => z.test | i+3 => P.unary i }

def priceBinding :
    Proof hypotheses (.eq (((z.bind k P).slots k d).code ((z.bind k P).priceChannel k d))
      (Layout.symbol k)) := by
  rw [Ports.priceCode]
  exact RootCode.yes _ _ (Fuel.priceOk k _ _)

def siteBinding :
    Proof hypotheses (.eq (((z.bind k P).slots k d).code ((z.bind k P).siteChannel k d))
      z.admission) := by
  rw [Ports.siteCode]
  exact z.admissionLaw

theorem unchangedControllers :
    let Q := z.bind k P
    (Q.slots k d).code (Q.scanner k d) = P.scan ∧
    (Q.slots k d).code (Q.tickets k d) = P.ticket ∧
    (Q.slots k d).code (Q.replies k d) = P.reply :=
  ⟨Ports.scanCode _ _ _,Ports.ticketCode _ _ _,Ports.replyCode _ _ _⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
