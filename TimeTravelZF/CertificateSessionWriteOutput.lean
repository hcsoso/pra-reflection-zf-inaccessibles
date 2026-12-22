import TimeTravelZF.CertificateSessionDynamicOutput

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


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (Case Output)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.DynamicOutput (successor machine evaluate compute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (two)


def updated (D : Session) (a table origin : Term n) (r : Output n) :=
  readyAt D.fuel D.site D.k D.init D.send D.reply D.scanner a r.time table
    r.journal r.labels r.tape r.frame r.shelf
    (two r.target (Exit.neg r.target)) r.values r.proofs r.target origin

def writeOutput (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    {origin : Term n} {r : Output n}
    (eq : Procedure slot Δ (.eq u (r.encode origin)))
    (next : Procedure slot Δ (updated D a table origin r))
    (tick : Procedure slot Δ (Internal.lower r.time (.unary .succ (clock t)))) :
    Procedure slot Δ (advances D a table t u) := by
  have tickEq : Procedure slot Δ (.eq (clock u) r.time) := .first lt (.first lt eq)
  exact join gt (Procedure.bound gt (.symm gt tickEq) (.small gt (.refl _)) tick)
    (putReturn gt lt eq next)

def outputAt (D : Session) (d : Case) (a t : Term n) :=
  successor d D.k D.fuel D.policy a (clock t) (fst (papers t)) (snd (papers t))
    (fst (localData t)) (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t))))

def later (gt : 3 < slot.arity) {x y : Term n}
    (p : Procedure slot Δ (Internal.lower x y)) :
    Procedure slot Δ (Internal.lower (.unary .succ x) y) := by
  let A := Formula.imp (Internal.lower (.var (n := 2) 0) (.var 1))
    (Internal.lower (.unary .succ (.var 0)) (.var 1))
  let σ : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  have law : Proof [] A := .impIntro (withinPrev (incBound (.logical (.premise .zero))))
  have small : Slot.formulaPeak A < 4 := by decide
  have r : Procedure slot Δ (A.subst σ) := .fixed σ law (Nat.lt_of_lt_of_le small gt)
  simp only [A,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst] at r
  exact r.impElim p

def outputTime (gt : 3 < slot.arity) (D : Session) (d : Case) (a t : Term n) :
    Procedure slot Δ (Internal.lower (outputAt D d a t).time (.unary .succ (clock t))) := by
  have first := later gt (Service.reflexive (Δ := Δ) gt (.unary .succ (clock t)))
  have second := later gt first
  cases d
  · exact first
  · exact first
  · exact second
  · exact second

def executeOutput (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (d : Case)
    (next : Procedure slot Δ (updated D a table (snd (snd (snd (clauses t)))) (outputAt D d a t))) :
    Procedure slot Δ (advances D a table t (.binary (machine d D.k D.fuel D.policy) a t)) :=
  writeOutput (r := outputAt D d a t) (origin := snd (snd (snd (clauses t)))) gt lt
    (.small gt (evaluate d D.k D.fuel D.policy a t)) next (outputTime gt D d a t)

end CommandProof
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded