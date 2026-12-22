import TimeTravelZF.CertificateSessionMinimumOpaqueAgreement
import TimeTravelZF.CertificateSessionMinimumShared

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (skipped)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Mode.Screen
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Routing (emitSelected updateSelected)
namespace MinimumBody
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

open CommandProof (advances)
open Arithmetic.Certificate
open History.Generate (triple)


namespace Opaque

set_option maxRecDepth 9000
open MinimumFold
open Slot (compiled)
open Scan (cons)
open ScannerCode (fixedP)


open Assembly Scan
open Pattern (Slots)
open History.Generate.Command

namespace Render
variable {m j : Nat} {S : Slot 2} {Ξ : List (Formula 2)} {σ : Slots 2 m}



namespace Context

open Slot.Shared (Keeps Preserves)
variable (r : Context m) (T : Slot 2)

def reframe : Context m := { r with S := T }

structure Fixed : Prop where
  waiting : Preserves T r.S (r.D.waitingState r.a r.table r.t)
  mode : Preserves T r.S (modeAt 2 r.t)
  fallback : T.code GateCode.fallback = r.S.code GateCode.fallback
  address : Keeps T r.S (Frozen.callAddress r.t)
  input : Keeps T r.S r.a
  state : Keeps T r.S r.t
  word : ∀ i, Keeps T r.S (r.wordArgs i)
  advanced : Preserves T r.S r.nextBody
  observed : Preserves T r.S r.wordBody

theorem appStable {xs : Fin j → Term m} (h : ∀ i, Keeps T r.S (xs i))
    (u : Term 2) : app T r.σ u xs = app r.S r.σ u xs := by
  funext d
  exact congrArg (appCode (.numeral j) u) (Slot.Shared.args h (r.σ d))

theorem unaryStable (z : Term m) (h : Keeps T r.S z) :
    ∀ i, Keeps T r.S ((Fin.cases z Fin.elim0 : Fin 1 → Term m) i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact Fin.elim0 j

theorem fallbackStable (z : Term m) (h : Keeps T r.S z)
    (eq : T.code GateCode.fallback = r.S.code GateCode.fallback) :
    Keeps T r.S (.unary GateCode.fallback z) :=
  Slot.Shared.app eq (r.unaryStable T z h)

theorem callStable (z : Term m) (h : Keeps T r.S z) (u : Term 2) :
    app T r.σ u (Fin.cases z Fin.elim0 : Fin 1 → Term m) 0 =
      app r.S r.σ u (Fin.cases z Fin.elim0 : Fin 1 → Term m) 0 :=
  congrFun (r.appStable T (r.unaryStable T z h) u) 0

theorem keepZero (S T : Slot 2) : Keeps T S (Term.zero (n := m)) :=
  Slot.Shared.app (f := .zero 0) (xs := Fin.elim0) rfl (fun i => Fin.elim0 i)

theorem keepOne : Keeps T r.S (Term.one (n := m)) :=
  Slot.Shared.app (f := .succ) rfl (r.unaryStable T _ (keepZero _ _))

theorem testStable {a t : Term m} (ha : Keeps T r.S a) (ht : Keeps T r.S t) :
    ∀ i, Keeps T r.S (triple a t .zero i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i =>
    cases i using Fin.cases with
    | zero => exact ht
    | succ i =>
      cases i using Fin.cases with
      | zero => exact keepZero _ _
      | succ i => exact Fin.elim0 i

theorem twoStable {a t : Term m} (ha : Keeps T r.S a) (ht : Keeps T r.S t) :
    ∀ i, Keeps T r.S ((Fin.cases a (Fin.cases t Fin.elim0) : Fin 2 → Term m) i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i =>
    cases i using Fin.cases with
    | zero => exact ht
    | succ i => exact Fin.elim0 i

theorem sameBodies : (r.reframe T).wordArgs = r.wordArgs ∧
    (r.reframe T).wordBody = r.wordBody ∧ (r.reframe T).nextBody = r.nextBody := by
  cases r
  exact ⟨rfl,rfl,rfl⟩

theorem stableNext (h : r.Fixed T) (u : Term 2) :
    (r.reframe T).advanced u = r.advanced u := by
  let args : Fin 2 → Term m := Fin.cases r.a (Fin.cases r.t Fin.elim0)
  have eq := r.appStable T (xs := args) (r.twoStable T h.input h.state) (Codes.packedCode u)
  unfold advanced
  rw [(r.sameBodies T).2.2]
  exact (h.advanced _).trans (congrArg (fun y => r.S.form (plug r.σ y) r.nextBody) eq)

theorem stableWord (h : r.Fixed T) (u : Term 2) :
    (r.reframe T).word u = r.word u := by
  unfold word
  rw [(r.sameBodies T).1]
  exact r.appStable T h.word u

theorem stableObserved (h : r.Fixed T) (u : Term 2) :
    (r.reframe T).observed u = r.observed u := by
  unfold observed
  rw [(r.sameBodies T).2.1, r.stableWord T h u]
  exact h.observed _

theorem fixedAgreement (h : r.Fixed T) : (r.reframe T).Agreement r where
  waiting := h.waiting _
  mode := h.mode _
  trueCode := r.keepOne T _
  fallback := r.fallbackStable T _ h.address h.fallback _
  called u := r.callStable T _ h.address u
  tested u := congrFun (r.appStable T (r.testStable T h.input h.state) u) 0
  physical u := congrFun (r.stableWord T h u) 0
  advanced := r.stableNext T h
  observed := r.stableObserved T h

end Context
end Render
end Opaque
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
