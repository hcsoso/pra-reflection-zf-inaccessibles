import TimeTravelZF.CertificateSessionHistoryStartController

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
namespace LaunchScan
open Arithmetic.Certificate.Parameter.ScanTable
open Arithmetic.Certificate.Parameter.ScanTable.FixedLookup
variable {q : Program 3} {x ctx : Term n}

/-- A true local rule still fails on an empty child. A successful
    scan at any rule certifies the nonzero premise needed at this one. -/
def anyChild : Program 3 := constNat 3 1

def promote (space : Space slot) (q : Program 3) : Transfers slot q anyChild := by
  intro m Γ x
  have gt := space.wide
  let A := TreeScan.accepted q x
  have hit : Procedure slot (A :: Γ) A := .logical (.premise .zero)
  refine .impIntro (.chainEq gt (openScan space anyChild x (positive gt hit)) ?_)
  let σ := TreeScan.input x (.unary (TreeScan.scan anyChild) (TreeScan.lhs x))
    (.unary (TreeScan.scan anyChild) (TreeScan.rhs x))
  have z : ArithmeticRow (A :: Γ) (.eq (.app (.zero 3) σ) .zero) :=
    ⟨.equation (.zero σ),fun _ _ => trivial⟩
  exact .small gt (.unaryApp .succ z)

structure TransferRoom (slot : Slot 2) : Prop where
  scan : Space slot
  clash : Slot.formulaPeak (ScanTable.Lift.schema clashRule) < slot.arity
  split : Slot.formulaPeak (ScanTable.Lift.schema splitRule) < slot.arity
  inst : Slot.formulaPeak (ScanTable.Lift.schema TreeScan.Inst.rule) < slot.arity

def clashAt (room : TransferRoom slot) (hit : Procedure slot Δ (TreeScan.enabled clashRule q x ctx)) :
    Procedure slot Δ (TreeScan.enabled clashRule anyChild x ctx) :=
  FixedLookup.move room.scan.wide (promote room.scan q) (FixedLookup.ignore (FixedLookup.clash _ _ _ _ _))
    room.clash hit

def splitAt (room : TransferRoom slot) (hit : Procedure slot Δ (TreeScan.enabled splitRule q x ctx)) :
    Procedure slot Δ (TreeScan.enabled splitRule anyChild x ctx) :=
  FixedLookup.move room.scan.wide (promote room.scan q) (FixedLookup.ignore (FixedLookup.split _ _ _ _ _))
    room.split hit

def instAt (room : TransferRoom slot)
    (hit : Procedure slot Δ (TreeScan.enabled TreeScan.Inst.rule q x ctx)) :
    Procedure slot Δ (TreeScan.enabled TreeScan.Inst.rule anyChild x ctx) :=
  FixedLookup.move room.scan.wide (promote room.scan q) (FixedLookup.inst _ _ _ _ _) room.inst hit

end LaunchScan
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
