import TimeTravelZF.BoundaryTITransferDraw
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended.TransferDraw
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

open TimeTravelZF.Expanded.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book renaming live → newLive
open TimeTravelZF.Expanded.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing renaming launch → newLaunch, launched → newLaunched
open TimeTravelZF.Expanded.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended renaming fire → newFire

def draw {A : Aux.F} {t : Aux.Num}
    (h : Reach (Index.start siteId) path ⟨.least A t,o,m₀,Γ⟩)
    (old : Proof Δ (newLive k init (emitAt k (send Index.sites k other rest)) (update k (respond Index.sites k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (deep : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs))
    (addressEq : Proof Δ (.eq x (Index.address (siteId,path)))) :
    Proof Δ (newLaunched k init (send Index.sites k other rest) (respond Index.sites k alternate fallback) scanner A t
      a i table labels log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf)) := by
  have answer := newFire h old deep addressEq
  exact newLaunch (Index.minimum h).2 t (.conjLeft answer) (.conjRight answer)

def fireLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (siteId : Index.Idx) (path : List Bool) (A : Aux.F) (t : Aux.Num)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (newLive k init (emitAt k (send Index.sites k other rest)) (update k (respond Index.sites k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (ArithmeticReturn.checks log shelf ctx xs cs)
    (.imp (.eq x (Index.address (siteId,path)))
      (newLaunched k init (send Index.sites k other rest) (respond Index.sites k alternate fallback) scanner A t
        a i table labels log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf))))

def drawInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (h : Reach (Index.start siteId) path ⟨.least A₀ term₀,o,m₀,Γ⟩) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (fireLaw k init other rest alternate fallback scanner siteId path A₀ term₀ (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  unfold fireLaw
  repeat apply Proof.impIntro
  exact draw h (next := .var 0) (pc := .var 9) (x := .var 8)
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended.TransferDraw
