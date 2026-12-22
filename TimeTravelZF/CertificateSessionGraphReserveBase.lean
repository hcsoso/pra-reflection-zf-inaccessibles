import TimeTravelZF.CertificateSessionGraphFileFacts

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.GraphReserve

open Arithmetic PRLogic Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Birth (boundedEdge)
open ProofTree.Depth.Ledger.Facts (pt)
variable {n : Nat}

/-- Facts shared by the counter request and the positive graph witness. -/
def allocated (k : Nat) (N v m w x : Term n) :=
  let src := Generate.decode v
  let mid := Generate.decode m
  let j := pt w .one
  let q := Series.handle k N src.log (debit src.board) j 1
  let u := Env.extended false w x
  let y := Env.extended false u q
  Formula.conj (Internal.lower (Frame.fuel mid.board) (.numeral 2))
    (.conj (Collect.reserve k N mid.board y)
    (.conj (Env.live (width k mid.board) (Env.obj y))
    (.conj (.eq (pt u (.numeral 2)) j)
      (boundedEdge (snapshot k mid.log mid.board) q j))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.GraphReserve
