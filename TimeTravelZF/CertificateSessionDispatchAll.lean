import TimeTravelZF.CertificateSessionModeTest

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


namespace CommandProof

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Waiting (modeSubst)


/-- The fallback is mode five. Its proof needs the elimination of the other
    eight modes before it can use the support lemma. -/
structure Actions where
  roof : Program 2
  collection : Program 2
  graph : Program 2
  counter : Program 2
  regular : Program 2
  minimum : Program 2
  left : Program 2
  right : Program 2
  collect : Program 2

def route (r : Actions) : Program 2 :=
  Program.ifOne (modeTest 6) r.roof
  (Program.ifOne (modeTest 7) r.collection
  (Program.ifOne (modeTest 8) r.graph
  (Program.ifOne (modeTest 9) r.counter
  (Program.ifOne (modeTest 1) r.regular
  (Program.ifOne (modeTest 2) r.minimum
  (Program.ifOne (modeTest 3) r.left
  (Program.ifOne (modeTest 4) r.right r.collect)))))))

def after6 (D : Session) (a table t : Term n) :=
  (modeAt 6 t).neg :: inputs D a table t

def after7 (D : Session) (a table t : Term n) :=
  (modeAt 7 t).neg :: after6 D a table t

def after8 (D : Session) (a table t : Term n) :=
  (modeAt 8 t).neg :: after7 D a table t

def after9 (D : Session) (a table t : Term n) :=
  (modeAt 9 t).neg :: after8 D a table t

def after1 (D : Session) (a table t : Term n) :=
  (modeAt 1 t).neg :: after9 D a table t

def after2 (D : Session) (a table t : Term n) :=
  (modeAt 2 t).neg :: after1 D a table t

def after3 (D : Session) (a table t : Term n) :=
  (modeAt 3 t).neg :: after2 D a table t

def after4 (D : Session) (a table t : Term n) :=
  (modeAt 4 t).neg :: after3 D a table t

structure Cases (slot : Slot 2) (D : Session) (r : Actions) (a table t : Term n) where
  roof : Procedure slot (modeAt 6 t :: inputs D a table t)
    (advances D a table t (.binary r.roof a t))
  collection : Procedure slot (modeAt 7 t :: after6 D a table t)
    (advances D a table t (.binary r.collection a t))
  graph : Procedure slot (modeAt 8 t :: after7 D a table t)
    (advances D a table t (.binary r.graph a t))
  counter : Procedure slot (modeAt 9 t :: after8 D a table t)
    (advances D a table t (.binary r.counter a t))
  regular : Procedure slot (modeAt 1 t :: after9 D a table t)
    (advances D a table t (.binary r.regular a t))
  minimum : Procedure slot (modeAt 2 t :: after1 D a table t)
    (advances D a table t (.binary r.minimum a t))
  left : Procedure slot (modeAt 3 t :: after2 D a table t)
    (advances D a table t (.binary r.left a t))
  right : Procedure slot (modeAt 4 t :: after3 D a table t)
    (advances D a table t (.binary r.right a t))
  collect : Procedure slot (after4 D a table t)
    (advances D a table t (.binary r.collect a t))

def dispatchAll (gt : 3 < slot.arity) {r : Actions} (h : Cases slot D r a table t) :
    Procedure slot (inputs D a table t) (advances D a table t (.binary (route r) a t)) := by
  refine casesOnMode gt 6 r.roof _ h.roof ?_
  refine casesOnMode gt 7 r.collection _ h.collection ?_
  refine casesOnMode gt 8 r.graph _ h.graph ?_
  refine casesOnMode gt 9 r.counter _ h.counter ?_
  refine casesOnMode gt 1 r.regular _ h.regular ?_
  refine casesOnMode gt 2 r.minimum _ h.minimum ?_
  refine casesOnMode gt 3 r.left _ h.left ?_
  refine casesOnMode gt 4 r.right _ h.right ?_
  exact h.collect

def compile (gt : 3 < slot.arity) {r : Actions} (eq : D.command = route r)
    (h : Cases slot D r (.var (n := n+3) (Fin.succ (Fin.succ 0))) (.var (Fin.succ 0)) (.var 0)) :
    checked D slot n := by
  unfold checked
  rw [eq]
  exact dispatchAll gt h

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded