import TimeTravelZF.CertificateSessionTagRun

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)

variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open TreeScan.Travel.Agreement
open ProofTree.Context (owner)
open Inaccessible.Deduction.Permanent
open Script.Scan TreeScan.Travel.Grid
open Aux ProofTree.Depth


def pairLaw (k : Nat) (σ : Fin 10 → Term n) :=
  let N := σ 0
  let tab := σ 1
  let p := σ 2
  let b := σ 3
  let g := σ 4
  let w := σ 5
  let ctx := σ 6
  let vs := σ 7
  let cs := σ 8
  let f := σ 9
  let l := Inputs.pick ctx cs f
  Formula.imp (Nested.Shelf.valid k N tab p b g (Travel.size g) w ctx vs cs)
    (.imp (Deep.aligned ctx vs cs)
      (.imp (Travel.mem ctx (Exit.neg f)) (.imp (Travel.mem ctx f)
        (.conj (moving k N tab p b g (owner l) f (Inputs.pick ctx vs (Exit.neg f))
          (Inputs.pick ctx cs (Exit.neg f)) (Inputs.pick ctx vs f) l) (Deep.ok l)))))


end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
