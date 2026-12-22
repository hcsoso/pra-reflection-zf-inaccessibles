import TimeTravelZF.CertificateSessionMinimumContextTableWiring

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

set_option maxHeartbeats 260000
set_option pp.maxSteps 85
set_option maxRecDepth 8000


open Admission.Verify (gateAt)
open PhysicalLaunch.FirstIssues.LeastStep.SiteCredit (rawCode)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Aux.Replay.Numeric.Internal


open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PathFold.Packed
open ContextCode (shrink)
open ContextCode.Vary (inputs)
open Scan (slots)
namespace Table
variable (k : Nat)
theorem gateSub (σ : Fin 2 → Term 2) (z : Term 2) :
    (RootCode.gate z).subst σ = RootCode.gate (z.subst σ) := by
  simp only [RootCode.gate,RootCode.guardTerm,Term.subst_ternary,Term.subst_binary,
    Term.subst_one,numberSubst]

theorem rawSub (σ : Fin 2 → Term 2) (z : Term 2) :
    (rawCode k z).subst σ = rawCode k (z.subst σ) := by
  simp only [rawCode,GateCode.wrap,GateCode.insert,GateCode.checked,GateCode.select,
    GateCode.less,GateCode.threeArgs,GateCode.app,Pattern.substCons,ScannerCode.fixedP,
    numberSubst,gateSub]

theorem wrapSub (σ : Fin 2 → Term 2) (z : Term 2) :
    (GateCode.wrap k (RootCode.gate z)).subst σ = GateCode.wrap k (RootCode.gate (z.subst σ)) := by
  simp only [GateCode.wrap,GateCode.insert,GateCode.checked,GateCode.select,
    GateCode.less,GateCode.threeArgs,GateCode.app,Pattern.substCons,numberSubst,gateSub]

def plug (t x y : Term 3) := (gateAt (.var 0) (.var 1)).subst (slots t (.binary Fuel.allowance x y))
def test (u : Term 3) := (rawCode k (.var 0)).subst (slots u .zero)
def wrap (u : Term 3) := (GateCode.wrap k (RootCode.gate (.var 0))).subst (slots u .zero)
def admit (u : Term 3) := plug (RootCode.gate (test k u)) (.var 0) (.var 1)

variable (σ : Fin 3 → Term 2) (u : Term 3)

theorem testEq : (test k u).subst σ = rawCode k (u.subst σ) := by
  rw [test,Specialize.termComp,rawSub]
  rfl

theorem wrapEq : (wrap k u).subst σ = GateCode.wrap k (RootCode.gate (u.subst σ)) := by
  rw [wrap,Specialize.termComp,wrapSub]
  rfl

theorem admitEq : (admit k u).subst σ =
    gateAt (RootCode.gate (rawCode k (u.subst σ))) (.binary Fuel.allowance (σ 0) (σ 1)) := by
  rw [admit,plug,Specialize.termComp,Admission.Verify.substGate]
  change gateAt ((RootCode.gate (test k u)).subst σ)
    ((Term.binary Fuel.allowance (.var 0) (.var 1)).subst σ) = _
  have eq : (RootCode.gate (test k u)).subst σ = RootCode.gate ((test k u).subst σ) := by
    simp only [RootCode.gate,RootCode.guardTerm,Term.subst_ternary,Term.subst_binary,
      Term.subst_one,numberSubst]
  rw [eq,testEq,Term.subst_binary]
  rfl

variable (b : Setup) (L : Aux.Ctx)
def source := b.C.gateSearch.symbol (cat (.var (n := 3) 2) (.numeral (ctxCode L))) (lift (fuel b.k))

theorem sourceEq (xs : Term 2) :
    (source b L).subst (bind xs) = lookup b.C.gate (catalogue xs L) (fuel b.k) := by
  rw [source,Search.symbol,Term.subst_binary,liftEq,cat,Term.subst_binary,numberSubst]
  rfl

def spec (U : Slot 3) : Slot 3 :=
  let g := source b L
  ⟨b.width,U.symbols,fun
    | 0 => .binary (Fuel.price b.k) (.var 0) (.var 1)
    | 1 => admit b.k g
    | 2 => test b.k g
    | 3 => wrap b.k g
    | 4 => g
    | j+5 => U.unarySymbols (j+5)⟩

theorem specialize (scan : Term 2 → Term 2) (U : Slot 3) (xs : Term 2)
    (h : Rename.slot (bind xs) U = slotAt b.k b.C b.ports b.z scan (catalogue xs L)) :
    Rename.slot (bind xs) (spec b L U) = slotAt b.k b.C b.ports b.z scan (catalogue xs L) := by
  let T := slotAt b.k b.C b.ports b.z scan (catalogue xs L)
  have equal : ∀ j, ((spec b L U).unarySymbols j).subst (bind xs) = T.unarySymbols j := by
    intro j
    match j with
    | 0 => rw [spec]; dsimp only; rw [Term.subst_binary]; rfl
    | 1 => exact (admitEq b.k (bind xs) (source b L)).trans (by rw [sourceEq]; rfl)
    | 2 => exact (testEq b.k (bind xs) (source b L)).trans (by rw [sourceEq]; rfl)
    | 3 => exact (wrapEq b.k (bind xs) (source b L)).trans (by rw [sourceEq]; rfl)
    | 4 => exact sourceEq b L xs
    | i+5 =>
      change (Rename.slot (bind xs) U).unarySymbols (i+5) = _
      rw [h]
  change Slot.mk b.width (Rename.slot (bind xs) U).symbols
    (fun j => ((spec b L U).unarySymbols j).subst (bind xs)) = _
  exact Eq.trans (congrArg (fun s => Slot.mk b.width s
    (fun j => ((spec b L U).unarySymbols j).subst (bind xs))) (congrArg Slot.symbols h))
    (congrArg (Slot.mk b.width T.symbols) (funext equal))

end Table
end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup
