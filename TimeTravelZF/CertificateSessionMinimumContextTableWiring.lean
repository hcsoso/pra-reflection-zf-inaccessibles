import TimeTravelZF.CertificateSessionMinimumSeedSelectionCatalogue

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


open Admission.Verify (gateAt)
open PhysicalLaunch.FirstIssues.LeastStep.SiteCredit (rawCode)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Aux.Replay.Numeric.Internal

variable (b : Setup)
def rawMark := (fieldsAt b.k b.C b.ports b.z (fun _ => .zero) .zero).rawAt b.k
  (channelsAt b.k b.C b.ports (fun _ => .zero) .zero)
def admMark := (fieldsAt b.k b.C b.ports b.z (fun _ => .zero) .zero).siteAtFrame b.k
  (channelsAt b.k b.C b.ports (fun _ => .zero) .zero)

structure Wiring (S : Slot 2) (x y g : Term 2) : Prop where
  price : S.code b.session.fuel = RootCode.gate (.binary (Fuel.price b.k) x y)
  raw : S.code b.rawMark = RootCode.gate (GateCode.wrap b.k (RootCode.gate g))
  adm : S.code b.admMark = RootCode.gate
    (gateAt (RootCode.gate (rawCode b.k g)) (.binary Fuel.allowance x y))
  inner : S.unarySymbols 4 = g

namespace Wiring
variable {b} {S : Slot 2} {x y g : Term 2}

def pay (e : b.Wiring S x y g) (fit : (SiteCredit.spaceCapacity b.k).width ≤ S.arity) :
    SiteCredit.Wire S b.session := by
  let space := ((SiteCredit.spaceCapacity b.k).fits S fit).screen
  refine ⟨⟨x,y,e.price⟩,g,?_⟩
  intro Ξ _
  have r : S.compiled Ξ (RootCode.gate (GateCode.wrap b.k (RootCode.gate g))) b.rawMark := by
    unfold Slot.compiled
    rw [e.raw]
    exact .refl _
  have a : S.compiled Ξ (RootCode.gate (gateAt (RootCode.gate (rawCode b.k g))
      (.binary Fuel.allowance x y))) b.admMark := by
    unfold Slot.compiled
    rw [e.adm]
    exact .refl _
  exact Admission.Verify.chooseCode space.wide (Slot.compiled.fixed _ space.numerical) a
    (Admission.Verify.chooseCode space.wide (Slot.compiled.fixed _ space.catalog) r
      (Slot.compiled.fixed _ space.fallback))

def admit {L : Aux.Ctx} {A : Aux.F} {xs c : Term 2}
    (e : b.Wiring S x y (lookup b.C.gate (catalogue xs L) c)) (hu : Generates b.C.gate)
    (fit : (SiteCredit.spaceCapacity b.k).width ≤ S.arity)
    (cap : gateWidth L ≤ S.arity) (mem : A ∈ L) :
    Accepts S b.session A := by
  let room := (SiteCredit.spaceCapacity b.k).fits S fit
  let gt := room.screen.wide
  let q := Slot.unaryMark (.proj (⟨3,gt⟩ : Fin S.arity))
  let g := lookup b.C.gate (catalogue xs L) c
  have inCode : S.code q = RootCode.gate g :=
    (Slot.markCode S _).trans (congrArg RootCode.gate e.inner)
  let raw := b.rawMark
  have outCode := e.raw
  have bound : max (Slot.peak (GateCode.chain L)) (allCosts L) < S.arity := cap
  have peak := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) bound
  have cost := Nat.lt_of_le_of_lt (within mem) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) bound)
  intro m Δ t r h
  refine TicketGate.accept (D := b.session) (slot := S) (A := A) (raw := raw) (admission := b.admMark) gt cost rfl ?_ t r h
  intro n Γ z seen facts
  have yes := passList (xs := xs) (b := c) hu gt peak inCode mem seen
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

end Wiring
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
