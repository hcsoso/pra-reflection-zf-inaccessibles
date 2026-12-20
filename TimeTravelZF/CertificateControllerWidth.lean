import TimeTravelZF.CertificateBudgetAgreement

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Ports
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Inaccessible.Induction.Transfer.Funded (Model)
variable (P : Ports) (k d : Nat)

/-- The catalogue gate for ordinary calls is separate from the broader
gate for site admission. -/
def ordinaryChannel : Program 1 := unaryMark (.proj
  (⟨1, Nat.lt_trans (by decide) (P.room k d).wide⟩ : Fin (P.slots k d).arity))

theorem ordinaryCode :
    (P.slots k d).code (P.ordinaryChannel k d) = RootCode.gate (P.unary 2) :=
  markCode _ _

def controllerWidth (k : Nat) :=
  max (launchLimit k) (max Uniform.Fields.requiredWidth
    (max (formulaPeak (Return.commandSchema k) + 1) (formulaPeak Return.membersSchema + 1)))

theorem returns (h : controllerWidth k ≤ d) : Return.Room k (P.slots k d) := by
  have w : d ≤ (P.slots k d).arity := Nat.le_max_right _ _
  unfold controllerWidth at h
  exact ⟨P.loadRoom k (by omega),by omega,by omega⟩

theorem serves (h : controllerWidth k ≤ d) (M : Model) : Service.Space M k (P.slots k d) :=
  ⟨(P.room k d).wide,(P.returns k d h).fields⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Ports

namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter.Slot (Ports)
variable (z : Fields) (k : Nat) (P : Ports)

def controller := z.bind k P

theorem ordinaryBinding (d : Nat) :
    let Q := z.controller k P
    (Q.slots k d).code (Q.ordinaryChannel k d) = RootCode.gate z.test :=
  Ports.ordinaryCode _ _ _

theorem fitsController : requiredWidth ≤ Ports.controllerWidth k := by
  unfold Ports.controllerWidth
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

def sitesAtWidth :=
  z.compiledSites k (Ports.controllerWidth k) P (fitsController k)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
