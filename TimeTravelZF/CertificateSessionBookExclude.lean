import TimeTravelZF.CertificateSessionBookKeep
import TimeTravelZF.CertificateSessionTerminal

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
set_option pp.maxSteps 300

namespace Session
variable {D : Session}



open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt restriction)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open TreeScan.Separate
variable {raw admission : Program 1}

open Script.Scan
namespace BookRead
variable {q : Program 3} {x g h l f : Term n}

/-- The same bound applies to every selected book, including a book whose
formula and child are supplied at run time. -/
structure Room (s : Slot 2) : Prop where
  wide : 3 < s.arity
  cell : Slot.formulaPeak (law Term.var) < s.arity
  keep : Slot.formulaPeak (keepSchema Term.var) < s.arity

def residual (q : Program 3) (x g f l : Term n) :=
  Formula.conj (TreeScan.enabled (TreeScan.Keep.rule 2) q x g).neg
    (selected q x g f l).neg

def exclude (room : Room slot) (f l : Term n)
    (off : Procedure slot Δ (restriction q x g).neg) :
    Procedure slot Δ (residual q x g f l) := by
  refine .impElim (.impIntro (join room.wide ?_ ?_)) off
  · exact .impIntro (.impElim (.logical (.premise (.succ .zero)))
      (keep room.wide room.keep (.logical (.premise .zero))))
  · exact .impIntro (.impElim (.logical (.premise (.succ .zero)))
      (singleton room.wide room.cell (.logical (.premise .zero))))

def excludeAt (room : Room slot) (f l : Term n)
    (off : Procedure slot Δ (D.unavailable u)) :
    Procedure slot Δ (residual D.scanner (Slot.registerNode u) (Slot.registerContext u) f l) :=
  exclude room f l off.conjLeft.conjLeft

end BookRead
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
