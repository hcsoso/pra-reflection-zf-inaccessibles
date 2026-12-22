import TimeTravelZF.CertificateSessionMinimumMajorantRowsFrame
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace LiftRows
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Replay.SetReply.Ticket.MobilePair
open Vault.Lower Path.Retain
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term



namespace Frame

structure Small (w : Aux.F → Frame n) : Prop where
  y : Arithmetic.Certificate.Majorant.Small (fun A => (w A).y)
  v : Arithmetic.Certificate.Majorant.Small (fun A => (w A).v)
  x : Arithmetic.Certificate.Majorant.Small (fun A => (w A).x)
  c : Arithmetic.Certificate.Majorant.Small (fun A => (w A).c)
  N : Arithmetic.Certificate.Majorant.Small (fun A => (w A).N)
  p : Arithmetic.Certificate.Majorant.Small (fun A => (w A).p)
  s : Arithmetic.Certificate.Majorant.Small (fun A => (w A).s)
  log : Arithmetic.Certificate.Majorant.Small (fun A => (w A).log)
  labels : Arithmetic.Certificate.Majorant.Small (fun A => (w A).labels)
  tape : Arithmetic.Certificate.Majorant.Small (fun A => (w A).tape)
  bound : Arithmetic.Certificate.Majorant.Small (fun A => (w A).bound)

variable {w : Aux.F → Frame n}

theorem smallOfCost (h : Below (fun A => (w A).cost)) : Small w := by
  unfold cost at h
  constructor
  · exact h.congr (fun _ => Nat.le_max_left ..)
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..))
  · exact h.congr (fun _ => Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..)) (Nat.le_max_right ..))

theorem Small.size (h : Small w) : Below (fun A => (w A).cost) :=
  h.y.envelope (h.v.envelope (h.x.envelope (h.c.envelope (h.N.envelope (h.p.envelope (h.s.envelope (h.log.envelope (h.labels.envelope (h.tape.envelope (h.bound.envelope (Below.constant 0)))))))))))

end Frame

theorem binSmall (f : Program 2) {u w : Aux.F → Term n} (hu : Small u) (hw : Small w) :
    Small (fun A => .binary f (u A) (w A)) :=
  (Equal.binary f (.refl hu) (.refl hw)).src

theorem unarySmall (f : Program 1) {u : Aux.F → Term n} (hu : Small u) :
    Small (fun A => .unary f (u A)) :=
by
  let xs (A : Aux.F) : Fin 1 → Term n := Fin.cases (u A) Fin.elim0
  have h : ∀ i, Small (fun A => xs A i) := Fin.cases hu (fun i => Fin.elim0 i)
  exact Below.app (f := fun _ => f) (xs := xs) (.constant _) h

theorem lhsSmall {u : Aux.F → Term n} (hu : Small u) : Small (fun A => lhs (u A)) :=
  unarySmall _ (unarySmall _ (unarySmall _ hu))

theorem rhsSmall {u : Aux.F → Term n} (hu : Small u) : Small (fun A => rhs (u A)) :=
  unarySmall _ (unarySmall _ (unarySmall _ hu))

theorem Frame.Small.ls {w : Aux.F → Frame n} (h : Frame.Small w) : Frame.Small (fun A => (w A).l) :=
  ⟨h.y,h.v,lhsSmall h.x,lhsSmall h.c,h.N,h.p,h.s,h.log,h.labels,h.tape,h.bound⟩

theorem Frame.Small.rs {w : Aux.F → Frame n} (h : Frame.Small w) : Frame.Small (fun A => (w A).r) :=
  ⟨h.y,h.v,rhsSmall h.x,rhsSmall h.c,h.N,h.p,h.s,h.log,h.labels,h.tape,h.bound⟩

theorem Frame.Small.bs (b : Bool) {w : Aux.F → Frame n} (h : Frame.Small w) :
    Frame.Small (fun A => (w A).bind b) :=
  ⟨binSmall _ h.y (lhsSmall h.x),binSmall _ h.v (lhsSmall h.x),rhsSmall h.x,lhsSmall h.c,
    h.N,h.p,h.s,h.log,h.labels,h.tape,h.bound⟩

def plan (n : Nat) : Lift.Plan (Frame n) where
  cost := Frame.cost
  l := Frame.l
  r := Frame.r
  obj w := w.bind false
  num w := w.bind true
  grows w hw := by
    have h := Frame.smallOfCost (w := w) hw
    exact ⟨h.ls.size,h.rs.size,(h.bs false).size,(h.bs true).size⟩

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
