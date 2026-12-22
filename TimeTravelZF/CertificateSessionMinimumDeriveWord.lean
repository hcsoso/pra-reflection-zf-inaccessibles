import TimeTravelZF.CertificateSessionMinimumDeriveWaiting
import TimeTravelZF.CertificateSessionOfferRead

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

def issueBudget (bq : Head q) (bu : Head u) (bv : Head v) (br : Head r) :
    Item (fun S => instruction k (machine k r r q u v u S).policy (packed (r S) k a) (.unary .succ (clock t))) := by
  dsimp only [Session.qAt,Session.policy,machine]
  derive_shared

def afterWordBudget (bq : Head q) (bu : Head u) (bv : Head v) (br : Head r) :
    Item (fun S => (machine k r r q u v u S).qAt a (.unary .succ (.unary .succ (clock t)))) := by
  dsimp only [Session.qAt,Session.policy,machine]
  derive_shared

def currentWordBudget (bq : Head q) (bu : Head u) (bv : Head v) (br : Head r) :
    Item (fun S => (reg k (machine k r r q u v u S).policy (packed (r S) k a) (.unary .succ (clock t)))) := by
  dsimp only [Session.qAt,Session.policy,machine]
  derive_shared

def followingWordBudget (bq : Head q) (bu : Head u) (bv : Head v) (br : Head r) :
    Item (fun S => (reg k (machine k r r q u v u S).policy (packed (r S) k a) (.unary .succ (.unary .succ (clock t))))) := by
  dsimp only [Session.qAt,Session.policy,machine]
  derive_shared

def pairWordBudget (bq : Head q) (bu : Head u) (bv : Head v) (br : Head r) :
    Item (fun S => Travel.pair (.unary .succ (clock t)) (reg k (machine k r r q u v u S).policy (packed (r S) k a) (.unary .succ (clock t)))) := by
  dsimp only [Session.qAt,Session.policy,machine]
  derive_shared

def offerWordBudget (bq : Head q) (bu : Head u) (bv : Head v) (br : Head r) :
    Item (fun S => Travel.pair (reg k (machine k r r q u v u S).policy (packed (r S) k a) (.unary .succ (clock t))) (Session.offer (reg k (machine k r r q u v u S).policy (packed (r S) k a) (.unary .succ (clock t))) t)) := by
  dsimp only [Session.qAt,Session.policy,machine]
  derive_shared

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
