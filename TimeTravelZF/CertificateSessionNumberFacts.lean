import TimeTravelZF.CertificateSessionNumberGuards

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


open Inputs Inputs.Archive Inputs.Archive.Links
open TreeScan.Travel.Agreement ProofTree.Depth
open Track.Batch (noteAt refAt)
open Mode.Screen
open Frozen (late signs)
open Script.Scan
open Answers
open History (numberSubst)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf fieldsAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable {p base prev z : Term n} {raw adm : Program 1}

def numberFacts (raw adm : Program 1) (k : Nat) (base z : Term n) :=
  Formula.conj (Travel.mem base z)
    (.conj (prior (Mode.Screen.ordinary k raw) z).neg
      (.conj (.eq (Frozen.addressOf z) .zero)
        (.conj (late z) (.conj (signs (sourceF z)) (prior adm z)))))

def numberFactsOf (room : SeedRoom D.k slot)
    (site : D.site = Mode.Screen.site D.k raw adm)
    (testEq : D.test = Mode.Screen.ordinary D.k raw)
    (p base a table t prev : Term n)
    (h : Procedure slot Δ (D.identified p base a table t prev)) :
    Procedure slot Δ (numberFacts raw adm D.k base (Frozen.callAddress t)) := by
  let z := Frozen.callAddress t
  have gt := room.wide
  have old := numberGuards room p base a table t prev h
  have saved := old.conjLeft
  have miss : Procedure slot Δ (prior D.test z).neg := h.conjLeft.conjRight.conjRight
  rw [site] at saved
  rw [testEq] at miss
  have earlier := Mode.Screen.location gt D.k raw adm z base saved miss old.conjRight
  have zero := Mode.Screen.addressZero gt _ z miss
  have rawRow := Mode.Screen.rawPrior gt D.k raw adm z saved miss
  exact join gt earlier (join gt miss (join gt zero rawRow))

def certifiedNumber (room : SeedRoom D.k slot)
    (site : D.site = Mode.Screen.site D.k raw adm)
    (testEq : D.test = Mode.Screen.ordinary D.k raw)
    (p base a table t prev : Term n)
    (h : Procedure slot Δ (D.certified p base a table t prev)) :
    Procedure slot Δ (.conj (D.certified p base a table t prev)
      (numberFacts raw adm D.k base (Frozen.callAddress t))) :=
  join room.wide h (numberFactsOf room site testEq p base a table t prev h.conjLeft)

end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded