import TimeTravelZF.CertificateSessionHistoryStartSelector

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


open ScanTable.FixedLookup.NumberGate (args)

/-- A reply reads both the prior register and the successor register.
    The original time is paired with the prior register. -/
structure Call (n : Nat) where
  u : Term n
  time : Term n
  next : Term n
  input : Term n
  current : Term n
  answer : Term n

namespace Call
variable (c : Call n)

def inputs := Menu.arguments c.u c.time c.next c.input c.current
def returns (f : Program 3) := Formula.eq c.answer (.app f c.inputs)
def rejects (p : Program 2) (f : Program 3) :=
  Formula.imp (c.returns f) (off p c.u)

def gateRead (room : MenuRoom slot) (p : Program 2) :
    Procedure slot Δ (.eq (.app (Menu.test p) c.inputs) (.app p (args c.u))) :=
  .chainEq room.wide (agrees room p c.u c.time c.next c.input c.current)
    (.small room.wide (evaluateGate p c.u))

def follow (room : MenuRoom slot) (p : Program 2) (f h : Program 3) :
    Procedure slot Δ (.conj
      (.imp (fires p c.u) (.eq (.app (ifOne (Menu.test p) f h) c.inputs) (.app f c.inputs)))
      (.imp (fires p c.u).neg (.eq (.app (ifOne (Menu.test p) f h) c.inputs) (.app h c.inputs)))) := by
  have gt := room.wide
  have branch (Ξ : List (Formula n)) := Gates.choose (Δ := Ξ) gt
    (Gates.selection (.refl (.app (Menu.test p) c.inputs)) (.refl (.app f c.inputs)) (.refl (.app h c.inputs)))
  refine join gt (.impIntro ?_) (.impIntro ?_)
  · exact (branch _).conjLeft.impElim (.chainEq gt (c.gateRead room p) (.logical (.premise .zero)))
  · exact (branch _).conjRight.impElim (Service.deny gt
      (.impIntro (.chainEq gt (.symm gt (c.gateRead room p)) (.logical (.premise .zero))))
      (.logical (.premise .zero)))

def combineRule (room : MenuRoom slot) (p q : Program 2) (f h : Program 3) :
    Procedure slot Δ (.imp (c.rejects p f) (.imp (c.rejects q h)
      (c.rejects (combine p q) (ifOne (Menu.test p) f h)))) := by
  let gt := room.wide
  let base := c.returns (ifOne (Menu.test p) f h) :: c.rejects q h :: c.rejects p f :: Δ
  refine .impIntro (.impIntro (.impIntro (toGate gt (.impIntro ?_))))
  refine Service.byCases (A := fires p c.u) gt (.impIntro ?_) (.impIntro ?_)
  · let Ξ := fires p c.u :: fires (combine p q) c.u :: base
    have hit : Procedure slot Ξ (fires p c.u) := .logical (.premise .zero)
    have out := (c.follow room p f h).conjLeft.impElim hit
    have stop : Procedure slot Ξ (c.rejects p f) :=
      .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
    exact (quiet gt (stop.impElim (.chainEq gt (.logical (.premise (.succ (.succ .zero)))) out))).impElim hit
  · let Ξ := (fires p c.u).neg :: fires (combine p q) c.u :: base
    have no : Procedure slot Ξ (fires p c.u).neg := .logical (.premise .zero)
    have out := (c.follow room p f h).conjRight.impElim no
    have stop : Procedure slot Ξ (c.rejects q h) := .logical (.premise (.succ (.succ (.succ .zero))))
    have right := (Gates.choose gt (Gates.selection (.refl (.app p (args c.u)))
      (.refl (.app p (args c.u))) (.refl (.app q (args c.u))))).conjRight.impElim no
    have hit : Procedure slot Ξ (fires q c.u) :=
      .chainEq gt (.symm gt right) (.logical (.premise (.succ .zero)))
    exact (quiet gt (stop.impElim (.chainEq gt (.logical (.premise (.succ (.succ .zero)))) out))).impElim hit

def empty (gt : 3 < slot.arity) (f : Program 3) :
    Procedure slot Δ (c.rejects (.zero 2) f) := by
  refine .impIntro (toGate gt (.small gt (.impIntro (.impElim ⟨.succNotZero .zero,fun _ _ => trivial⟩ ?_))))
  exact .eqTrans (.symmEq (.logical (.premise .zero))) ⟨.equation (.zero _),fun _ _ => trivial⟩

end Call

end PhysicalLaunch
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
