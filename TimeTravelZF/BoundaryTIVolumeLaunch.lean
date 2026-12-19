import TimeTravelZF.BoundaryTIVolumeDraw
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

def fireLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (b : Book) (addr : Term n) (A : Aux.F) (t : Aux.Num)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (newLive (Volume.bodies b) k init (emitAt k (send (Volume.sites b) k other rest)) (update k (respond (Volume.sites b) k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (ArithmeticReturn.checks log shelf ctx xs cs)
    (.imp (.eq x addr)
      (newLaunched (Volume.bodies b) k init (send (Volume.sites b) k other rest) (respond (Volume.sites b) k alternate fallback) scanner A t
        a i table labels log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf))))

def drawInPRA (b : Book) (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (valid : TreeScan.Library.Site.Valid ⟨.least A₀ term₀,o,m₀,Γ⟩)
    (hit : (A₀,term₀) ∈ Volume.sites b ∧ A₀ ∈ Volume.bodies b) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (fireLaw k init other rest alternate fallback scanner b (Library.Encode.code ⟨.least A₀ term₀,o,m₀,Γ⟩) A₀ term₀ (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  unfold fireLaw
  repeat apply Proof.impIntro
  exact launchAt _ _ hit.1 hit.2 valid (next := .var 0) (pc := .var 9) (x := .var 8)
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))


def drawLaw (b : Book) (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (A : Aux.F) (t : Aux.Num) (o m : Nat) (Γ : Aux.Ctx) :=
  Formula.close 13 (fireLaw k init other rest alternate fallback scanner b
    (Library.Encode.code ⟨.least A t,o,m,Γ⟩) A t
    (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
    (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))

def newDraw (b : Book) (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (h : Reach (Volume.start b) path ⟨.least A₀ term₀,o,m₀,Γ⟩) :
    Proof [] (drawLaw b k init other rest alternate fallback scanner A₀ term₀ o m₀ Γ) :=
  drawInPRA b k init other rest alternate fallback scanner (h.valid (Volume.valid b)) (Volume.minimum b h)

def fixedDraw (b : Book) (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (h : Reach (Index.start siteId) path ⟨.least A₀ term₀,o,m₀,Γ⟩) :
    Proof [] (drawLaw b k init other rest alternate fallback scanner A₀ term₀ o m₀ Γ) :=
  drawInPRA b k init other rest alternate fallback scanner (h.valid (Index.valid siteId)) (Volume.fixedMinimum b h)

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended.General.Draw
