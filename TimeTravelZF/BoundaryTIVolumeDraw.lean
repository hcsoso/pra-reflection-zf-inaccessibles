import TimeTravelZF.BoundaryTIVolumeGenerate
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended.General.Draw
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open TimeTravelZF.Inaccessible.Induction.Transfer.Index
open TimeTravelZF.Inaccessible.Induction.Transfer
open Travel.Agreement Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Reach)
open TreeScan.Library.Encode (presentAt)
open Source.Quote (form num)
open Inputs.Archive.Links (memberBridge)
open Ledger
variable {n k : Nat} {Δ : List (Formula n)} {other alternate fallback rest scanner : Program 3}
variable {init : Program 1} {a i table pc x log labels w shelf ctx xs cs next : Term n}
variable {o m₀ : Nat} {siteId : Index.Idx} {path : List Bool} {A₀ : Aux.F} {term₀ : Aux.Num} {Γ : Aux.Ctx}

open TimeTravelZF.ParametricCatalog.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book renaming live → newLive
open TimeTravelZF.ParametricCatalog.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing renaming launch → newLaunch, launched → newLaunched
open TimeTravelZF.ParametricCatalog.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended.General renaming issue → newIssue


def launchAt {A : Aux.F} {t : Aux.Num} (sites : List (Aux.F × Aux.Num)) (catalog : List Aux.F)
    (hit : (A,t) ∈ sites) (body : A ∈ catalog)
    (valid : TreeScan.Library.Site.Valid ⟨.least A t,o,m₀,Γ⟩)
    (old : Proof Δ (newLive catalog k init (emitAt k (send sites k other rest)) (update k (respond sites k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (deep : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs))
    (addressEq : Proof Δ (.eq x (Library.Encode.code ⟨.least A t,o,m₀,Γ⟩))) :
    Proof Δ (newLaunched catalog k init (send sites k other rest) (respond sites k alternate fallback) scanner A t
      a i table labels log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf)) := by
  have answer := newIssue catalog sites hit valid old deep addressEq
  exact newLaunch catalog body t (.conjLeft answer) (.conjRight answer)

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended.General.Draw
