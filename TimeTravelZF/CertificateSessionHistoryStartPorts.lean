import TimeTravelZF.CertificateSessionHistoryStartAgreement
import TimeTravelZF.CertificateUnaryBinding
import TimeTravelZF.CertificateGuardPorts

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
variable {n m : Nat} {Δ : List (Formula 2)} {P Q : Ports}
set_option maxHeartbeats 600000

structure PortAgreement (Δ : List (Formula 2)) (P Q : Ports) where
  width : P.minimumArity = Q.minimumArity
  scan : Proof Δ (.eq P.scan Q.scan)
  ticket : Proof Δ (.eq P.ticket Q.ticket)
  reply : Proof Δ (.eq P.reply Q.reply)
  unary : ∀ i, Proof Δ (.eq (P.unary i) (Q.unary i))

namespace PortAgreement
variable (a : PortAgreement Δ P Q)
variable {x x' y y' z z' : Term 2}

def protect (e : Proof Δ (.eq x x')) :
    Proof Δ (.eq (RootCode.guardThree x) (RootCode.guardThree x')) :=
  mapThree RootCode.guardP (mapTwo Symbol.valid e (.refl _)) e (.refl _)

def record (w : Term 2) (e : Proof Δ (.eq x x')) :
    Proof Δ (.eq (RootCode.record w x) (RootCode.record w x')) :=
  mapThree RootCode.guardP (mapTwo Sentence.valid e (.refl _)) e (.refl _)

def slots (k d : Nat) : Agreement Δ (P.slots k d) (Q.slots k d) where
  arity := by simp only [Ports.slots,a.width]
  symbols
    | 0 => a.scan
    | 1 => a.ticket
    | _+2 => a.reply
  unary := a.unary

def frame (z : Uniform.Fields) (k : Nat) : Agreement Δ (z.frame k P) (z.frame k Q) :=
  let h : PortAgreement Δ (z.bind k P) (z.bind k Q) := {
    width := a.width
    scan := a.scan
    ticket := a.ticket
    reply := a.reply
    unary := fun
      | 0 => .refl _
      | 1 => .refl _
      | 2 => .refl _
      | i+3 => a.unary i }
  h.slots _ _

def guarded : PortAgreement Δ P.guarded Q.guarded where
  width := a.width
  scan := protect a.scan
  ticket := protect a.ticket
  reply := protect a.reply
  unary := a.unary

def reserve (d : Nat) : PortAgreement Δ
    { P with minimumArity := max P.minimumArity d }
    { Q with minimumArity := max Q.minimumArity d } where
  width := congrArg (fun i => max i d) a.width
  scan := a.scan
  ticket := a.ticket
  reply := a.reply
  unary := a.unary

def installed (P : Ports) (e : Proof Δ (.eq x x')) :
    PortAgreement Δ { P with scan := x } { P with scan := x' } :=
  ⟨rfl,e,.refl _,.refl _,fun _ => .refl _⟩

end PortAgreement


end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
