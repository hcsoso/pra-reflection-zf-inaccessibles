import TimeTravelZF.CertificateControllerFrame

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Symbolic
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer.Funded (Model)
open TreeScan TreeScan.Travel TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (demand)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog (fields)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing (stored)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Scan renaming holds → vaultHolds
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.Credit (funded)
variable {m : Nat}

def source (fuel : Program 1) (scanner : Program 3) (p j f l w ctx : Term m) :=
  Formula.imp (Script.Scan.nonzeroTerm l)
    (.conj (TreeScan.provesAt scanner l (TreeScan.push f ctx))
      (.conj (TreeScan.Travel.Agreement.WidthScan.valid l (Travel.size (Env.obj w)))
        (.conj (Internal.lower (.unary fuel p) (demand l)) (Env.live j (Env.obj w)))))

def inspector (fuel : Program 1) (scanner : Program 3) : Program 2 :=
  .comp (Test.code (source fuel scanner (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))) fields

def journal (fuel : Program 1) (scanner : Program 3) (p log : Term m) :=
  Archive.Entries.allAt (inspector fuel scanner) log p

def file (k : Nat) (fuel : Program 1) (scanner : Program 3)
    (a N table p labels tape log shelf : Term m) :=
  Formula.conj (stored k N table p labels log shelf)
    (.conj (journal fuel scanner a log)
      (.conj (vaultHolds k labels tape p log shelf) (funded log)))

def saved (k : Nat) (fuel : Program 1) (scanner : Program 3) : Formula 29 :=
  file k fuel scanner (.var 20) (.var 21) (.var 27) (.var 0) (.var 17) (.var 18) (.var 10) (.var 19)

theorem specialize (M : Model) (k : Nat) (scanner : Program 3) :
    saved k (M.fuel k) scanner = FamilyCode.journal k M scanner := rfl

end TimeTravelZF.Arithmetic.Certificate.Symbolic
