import TimeTravelZF.CertificateSessionMinimumDeriveWord
import TimeTravelZF.CertificateSessionMinimumOpaqueFixed
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open Inaccessible.Induction.Provenance.Restart
open Cutoff.Guarded Dynamic Dynamic.Session
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

set_option maxHeartbeats 1200000
variable {n : Nat} {u v : Slot 2 → Program 3} {q r : Slot 2 → Program 1}
variable (k : Nat)
variable (a t : Term n)


open MinimumBody.Opaque.Render (Context)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable {s : Slot 2 → Program 1} {c : Slot 2 → Program 3}

def pairItem {x y : Slot 2 → Term n} (hx : Item x) (hy : Item y) :
    Item (fun S => Travel.pair (x S) (y S)) := by derive_shared

def fixedBudget (table : Term n)
    (bq : Head q) (bu : Head u) (bv : Head v) (br : Head r) (bs : Head s) (bc : Head c) :
    Budget (fun S T => ∀ (σ : Pattern.Slots 2 n) (test : Program 1) (cmd : Program 2),
      (Context.mk T σ ⟨k,r S,s S,test,q S,u S,v S,c S,cmd⟩ a table t).Fixed S) := by
  let wait := waiting k br bs bq bu bv bc (expression a) (expression table) (expression t)
  let arg := input k br (expression a)
  let val := expression (.var (n := n+1) 0)
  let active := activeState k br bs bq bu bv bc (expression (rise a))
    (expression (rise table)) val
  let smaller := fixedLaw (Internal.lower (clock (.var (n := n+1) 0))
    (.unary .succ (clock (rise t))))
  let j := expression (.unary .succ (clock t))
  let now := lifted (currentWordBudget k a t bq bu bv br)
  let later := lifted (followingWordBudget k a t bq bu bv br)
  let send := term3 (constant (Redirect.tickets k)) (lifted j) (pairItem now val) (lifted arg)
  let update := term3 (constant (Redirect.updates k)) (lifted (pairWordBudget k a t bq bu bv br))
    (pairItem later val) (lifted arg)
  let both := conjLaw (eqLaw (lifted (issueBudget k a t bq bu bv br)) send)
    (eqLaw (lifted (afterWordBudget k a t bq bu bv br)) update)
  let all := (wait.pair ((fixedLaw (modeAt 2 t)).pair ((constant GateCode.fallback).pair ((expression (Inaccessible.Induction.Provenance.Frozen.callAddress t)).pair ((expression a).pair ((expression t).pair (j.pair ((offerWordBudget k a t bq bu bv br).pair (arg.pair ((conjLaw smaller active).pair both))))))))))
  refine all.map ?_
  intro S T _ e σ test cmd
  rcases e with ⟨hw,hm,hf,hd,ha,ht,hj,ho,hg,hn,hb⟩
  refine ⟨hw,hm,hf,hd,ha,ht,?_,hn,hb⟩
  intro i
  exact Fin.cases hj (Fin.cases ho (Fin.cases hg (fun j => Fin.elim0 j))) i

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
