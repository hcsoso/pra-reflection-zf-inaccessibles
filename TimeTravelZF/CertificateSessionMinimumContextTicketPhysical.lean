import TimeTravelZF.CertificateSessionMinimumContextTicketRelay
import TimeTravelZF.CertificateSessionMinimumContextLeastFundedPhysical

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
open Program PRLogic PRA Parameter Coding
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.PhysicalLaunch.FirstIssues.LeastStep
open Admission.Verify.Ticket
open AddressCode (ctxCode)
open Aux.Replay.Numeric.Internal.TreeScan.Travel (cat)
open Inaccessible.Induction.Transfer (Index.bodies)

set_option maxHeartbeats 1500000
set_option pp.maxSteps 85
set_option maxRecDepth 8000

def costAt (A : Aux.F) := Slot.formulaPeak (TicketGate.law A (.var (n := 2) 0) (.var 1))

def allCosts : List Aux.F → Nat
  | [] => 0
  | A :: L => max (costAt A) (allCosts L)

theorem within {A : Aux.F} {L : List Aux.F} (h : A ∈ L) : costAt A ≤ allCosts L := by
  induction L with
  | nil => contradiction
  | cons B L ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

def gateWidth (L : List Aux.F) := (max (Slot.peak (GateCode.chain L)) (allCosts L)).succ

variable (b : Setup) (scan : Term 2 → Term 2)
variable {A : Aux.F} {L : List Aux.F}

def catalogue (xs : Term 2) (L : List Aux.F) := cat xs (.numeral (ctxCode L))

def admitAt (xs : Term 2) (hu : Generates b.C.gate)
    (fit : (SiteCredit.spaceCapacity b.k).width ≤ b.width)
    (cap : gateWidth L ≤ b.width) (mem : A ∈ L) :
    Accepts (slotAt b.k b.C b.ports b.z scan (catalogue xs L)) b.session A := by
  let ys := catalogue xs L
  let w := fieldsAt b.k b.C b.ports b.z scan ys
  let P := channelsAt b.k b.C b.ports scan ys
  let S := slotAt b.k b.C b.ports b.z scan ys
  let room := (SiteCredit.spaceCapacity b.k).fits S fit
  let gt := room.screen.wide
  let q := w.suffixAt b.k P gt
  let raw := w.rawAt b.k P
  let g := lookup b.C.gate ys (fuel b.k)
  have inst := installed b.k b.C b.ports scan ys
  have inCode : S.code q = RootCode.gate g :=
    (w.suffixAtCode b.k P gt).trans (congrArg RootCode.gate inst.inner)
  have outCode : S.code raw = RootCode.gate (GateCode.wrap b.k (RootCode.gate g)) :=
    (w.rawAtCode b.k P).trans (congrArg RootCode.gate inst.gate)
  have bound : max (Slot.peak (GateCode.chain L)) (allCosts L) < S.arity := cap
  have peak := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) bound
  have cost := Nat.lt_of_le_of_lt (within mem) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) bound)
  intro m Δ t r h
  refine TicketGate.accept (D := b.session) (slot := S) (A := A) (raw := raw) (admission := w.siteAtFrame b.k P) gt cost rfl ?_ t r h
  intro n Γ z seen facts
  have yes := passList (xs := xs) (b := fuel b.k) hu gt peak inCode mem seen
  have paid := TicketGate.admitted gt b.k facts yes
  refine relay gt ?_ paid
  intro Ξ ok
  have inner : S.compiled Ξ (RootCode.gate g) q := by
    unfold Slot.compiled
    rw [inCode]
    exact .refl _
  change Proof Ξ (.eq (S.code (SiteCredit.raw b.k q)) (S.code raw))
  rw [outCode]
  exact (Slot.MinimumGate.guarded room.gate ok inner).symmEq

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
