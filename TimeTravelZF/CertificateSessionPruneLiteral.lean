import TimeTravelZF.CertificateSessionPruneBasic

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
namespace Prune
variable {q left right : Program 3} {x g h l f : Term n}

open Inaccessible.Induction.Transfer

/-- The four remaining literal alternatives are precisely the additional
refutations needed to pass through the literal and basic layers. -/
def others (q : Program 3) (u : Term n) :=
  Formula.conj (ruleAt (Literal.rule Literal.successorBody) q u).neg
    (.conj (ruleAt TreeScan.Inst.rule q u).neg
      (.conj (ruleAt TreeScan.splitRule q u).neg (ruleAt TreeScan.clashRule q u).neg))

def literals (room : BookRead.Room slot) (r : Program 3)
    (off : Procedure slot Δ (D.unavailable u))
    (rest : Procedure slot Δ (others D.scanner u))
    (hit : Procedure slot Δ (ruleAt (Literal.steps (Reader.basic r)) D.scanner u)) :
    Procedure slot Δ (ruleAt r D.scanner u) := by
  have gt := room.wide
  have inst := peel gt rest.conjLeft hit
  have split := peel gt rest.conjRight.conjLeft inst
  have cut := peel gt rest.conjRight.conjRight.conjLeft split
  have clash := skipCut gt _ off cut
  exact advance room r off (peel gt rest.conjRight.conjRight.conjRight clash)

def literalLaw (D : Session) (r : Program 3) (u : Term n) :=
  Formula.imp (D.unavailable u) (.imp (others D.scanner u)
    (.imp (ruleAt (Literal.steps (Reader.basic r)) D.scanner u) (ruleAt r D.scanner u)))

def literalProcedure (room : BookRead.Room slot) (D : Session) (r : Program 3) (u : Term n) :
    Procedure slot Δ (literalLaw D r u) :=
  .impIntro (.impIntro (.impIntro (literals room r
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

end Prune
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
