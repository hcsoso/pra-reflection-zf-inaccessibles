import TimeTravelZF.CertificateSessionHistoryStartPhysical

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
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


def fieldsAt (u i v g r : Term n) :=
  Formula.conj (.eq (.ternary (Response.compile (.var 4)) (Travel.pair i r) (Travel.pair v (Menu.originAt u)) g) (Read.subject u))
    (.eq (.ternary (Response.compile (.var 6)) (Travel.pair i r) (Travel.pair v (Menu.originAt u)) g) (Read.context u))

def fieldsProof (u i v g r : Term n) : Proof [] (fieldsAt u i v g r) := by
  let t := snd (snd u)
  have h (l : Fin 11) := Response.read (Δ := []) (.var l) i v g r
    (fst (Replay.headPair t)) (Read.subject u) (fst (Replay.data t)) (Read.context u)
    (snd (Replay.inputs t)) (fst (Replay.evidence t)) (fst (Replay.books t)) (snd (Replay.books t))
  exact .conjIntro (h 4) (h 6)

def fieldsLaw := fieldsAt (.var (n := 5) 0) (.var 1) (.var 2) (.var 3) (.var 4)

structure MenuRoom (slot : Slot 2) : Prop where
  wide : 3 < slot.arity
  read : 11 < slot.arity
  fields : Slot.formulaPeak fieldsLaw < slot.arity

def menuCapacity : Capacity MenuRoom := by derive_capacity

def fields (room : MenuRoom slot) (u i v g r : Term n) :
    Procedure slot Δ (fieldsAt u i v g r) := by
  let σ : Fin 5 → Term n := Fin.cases u (Fin.cases i (History.Generate.triple v g r))
  have h : Procedure slot Δ (fieldsLaw.subst σ) := .fixed σ (fieldsProof _ _ _ _ _) room.fields
  simp only [fieldsLaw,fieldsAt,Menu.originAt,queueBranch,taggedWord,
    Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Travel.pair,
    Read.subject,Read.context,Replay.data,Replay.headPair,Replay.inputs,Replay.books,Replay.evidence,
    fst,snd,History.numberSubst,Term.subst] at h
  exact h

def expand (room : MenuRoom slot) (t : Term 11) (σ : Fin 3 → Term n) :
    Procedure slot Δ (.eq (.app (Response.compile t) σ)
      (.app (Inputs.Test.term t) (argumentTerms σ Response.selectors))) where
  run ok v G := slot.reuse ok v G (.equation (.comp _ _ _)) (fun h => (Nat.ne_of_lt room.read) h.2)

def argument (room : MenuRoom slot) (l : Fin 11) (σ : Fin 3 → Term n) :
    Procedure slot Δ (.eq (.app (Response.compile (.var l)) σ)
      (.app (.proj l) (argumentTerms σ Response.selectors))) :=
  expand room (.var l) σ

/-- A variable gate is applied to the same pair of fields in the register
    and in the dispatch arguments. Only the fixed projections are reused. -/
def agrees (room : MenuRoom slot) (p : Program 2) (u i v g r : Term n) :
    Procedure slot Δ (.eq (.app (Menu.test p) (Menu.arguments u i v g r)) (.unary (Menu.gate p) u)) := by
  let gt := room.wide
  let σ := Menu.arguments u i v g r
  have h := fields (Δ := Δ) room u i v g r
  refine .chainEq gt (expand room (.binary p (.var 4) (.var 6)) σ) ?_
  refine .chainEq gt ?_ (.small gt (evaluateGate p u).symmEq)
  exact Procedure.applyTwo gt p (.chainEq gt (.symm gt (argument room 4 σ)) h.conjLeft)
    (.chainEq gt (.symm gt (argument room 6 σ)) h.conjRight)

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
