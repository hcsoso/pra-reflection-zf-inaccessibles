import TimeTravelZF.CertificateSessionObserveRow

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


open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
variable {p labels extra : Term n} {src : Row n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Arithmetic.Certificate.Symbolic (journal)
variable {base aux : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open TreeScan.Travel.Agreement
open ProofTree.Context (owner)
open Inaccessible.Deduction.Permanent
open Script.Scan TreeScan.Travel.Grid
open Aux ProofTree.Depth


def pairProof (k : Nat) : Proof [] (pairLaw k Term.var) :=
  .impIntro (.impIntro (.impIntro (.impIntro (Frozen.choosePair
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))))

theorem pairSub (k : Nat) (σ : Fin 10 → Term n) :
    (pairLaw k Term.var).subst σ = pairLaw k σ := by
  unfold pairLaw
  simp only [Formula.subst,subMoving,Term.subst]
  (subst_formulas Nested.Shelf.valid Deep.aligned Travel.mem Deep.ok owner Inputs.pick Exit.neg Travel.size)
  all_goals rfl

def pairInstance {k : Nat} (bound : Slot.formulaPeak (pairLaw k Term.var) < slot.arity)
    (σ : Fin 10 → Term n) : Procedure slot Δ (pairLaw k σ) := by
  rw [← pairSub]
  exact .fixed σ (pairProof k) bound

def selected (D : Session) (N a table t : Term n) :=
  let dst := D.row a t
  let s := Frozen.pairState dst t
  Formula.conj (moving D.k N table dst.log dst.board
    s.log s.frame s.body s.payload s.receiverTree s.argument s.argumentTree)
    (Deep.ok s.argumentTree)

def selectPair (bound : Slot.formulaPeak (pairLaw D.k Term.var) < slot.arity)
    {N : Term n}
    (h : Procedure slot Δ (D.active a table t))
    (snap : Procedure slot Δ (D.snapshot N p a table t)) :
    Procedure slot Δ (D.selected N a table t) := by
  let dst := D.row a t
  let σ : Fin 10 → Term n := fun i =>
    [N,table,dst.log,dst.board,fst (papers t),fst (snd (localData t)),
      fst (fst (clauses t)),snd (fst (clauses t)),fst (snd (clauses t)),
      fst (snd (snd (clauses t)))].getD i.val .zero
  have rows := snap.conjRight
  have rest := h.conjRight.conjRight.conjRight
  have law := pairInstance (Δ := Δ) bound σ
  exact (((law.impElim rows.conjLeft).impElim rows.conjRight.conjRight.conjLeft).impElim
    rest.conjLeft).impElim rest.conjRight.conjLeft

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
