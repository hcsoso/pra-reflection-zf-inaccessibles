import TimeTravelZF.CertificateSessionCapacity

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



open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TreeScan.Separate
variable {raw admission : Program 1}

private def ruledOut {A B : Formula n}
    (h : Procedure slot Δ A)
    (f : Procedure slot (B :: A :: Δ) A → Procedure slot (B :: A :: Δ) B →
      Procedure slot (B :: A :: Δ) .falsum) :
    Procedure slot Δ B.neg :=
  .impElim (.impIntro (.impIntro (f (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))) h

def directDisabled (room : SessionRoom D.k slot) (a table u : Term n)
    (last : Procedure slot Δ (Slot.finalRegister D a table u)) :
    Procedure slot Δ (Frozen.Registers.disabled D.scanner u) := by
  have gt := room.sets.wide
  exact join gt (ruledOut last (noRestriction room.restriction a table u))
    (join gt (ruledOut last (noCut room.cut a table u))
      (join gt (ruledOut last (noUnpack room.unpack a table u))
        (ruledOut last (noWitness room.witness a table u))))

def unavailable (D : Session) (u : Term n) :=
  Formula.conj (Frozen.Registers.disabled D.scanner u)
    (.conj (ruleAt SetKeys.insertRule D.scanner u).neg (ruleAt Replace.rule D.scanner u).neg)

def directUnavailable (room : SessionRoom D.k slot)
    (gate : D.site = Mode.Screen.site D.k raw admission) (a table u : Term n)
    (last : Procedure slot Δ (Slot.finalRegister D a table u)) :
    Procedure slot Δ (D.unavailable u) := by
  have gt := room.sets.wide
  exact join gt (directDisabled room a table u last)
    (join gt (ruledOut last (noInsertion room.sets gate a table u))
      (ruledOut last (noCollection room.sets gate a table u)))

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded