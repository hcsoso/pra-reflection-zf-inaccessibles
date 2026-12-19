import TimeTravelZF.BoundaryTIVolumeCatalog
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended.General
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


def issue {A : Aux.F} {t : Aux.Num}
    (sites : List (Aux.F × Aux.Num)) (hit : (A,t) ∈ sites)
    (valid : TreeScan.Library.Site.Valid ⟨.least A t,o,m₀,Γ⟩)
    (old : Proof Δ (live k init (emitAt k (send sites k other rest)) (update k (respond sites k alternate fallback))
      scanner a i table pc x log labels w shelf ctx xs cs next))
    (deep : Proof Δ (ArithmeticReturn.checks log shelf ctx xs cs))
    (addressEq : Proof Δ (.eq x (Library.Encode.code ⟨.least A t,o,m₀,Γ⟩))) :
    Proof Δ (ready k init (send sites k other rest) (respond sites k alternate fallback) scanner A t
      a i table labels log shelf w ctx xs cs (Decode.branch pc x w ctx xs cs log shelf)) := by
  have state := Proof.conjLeft old
  have site := Proof.conjLeft (Proof.conjRight state)
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight state))
  have checks := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have entry := Proof.conjLeft (Proof.conjRight site)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight data))
  have ok := valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  have checked := Proof.conjLeft (TreeScan.recover (Proof.conjRight (Proof.conjRight (Proof.conjRight data))))
  have same := ((TreeScan.ctxMap addressEq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans checked
  have present := TreeScan.Library.Encode.ident (Δ := Δ) (form (A.instN t))
  have absent := TreeScan.Library.Encode.tag (Δ := Δ) 8 (Minimum.goalEq A)
  have yes := memberBridge (presentAt same ok.1.2 present)
  have no := memberBridge (presentAt same ok.2 absent)
  have cur := Proof.conjLeft (Proof.conjLeft state)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have credit := originalCost rows safe no
  have args := TreeScan.Library.Encode.join
    (TreeScan.Library.Encode.join (TreeScan.Library.Encode.ident (form A)) (TreeScan.Library.Encode.ident (num t)))
    (TreeScan.Library.Encode.join present (TreeScan.Library.Encode.ident (form (Aux.leastNumber A).neg)))
  have shape := TreeScan.Library.Encode.cell 0 (TreeScan.Library.Encode.tag 26 args) same
    TreeScan.Library.Encode.zero TreeScan.Library.Encode.zero
  have cell := addressEq.eqTrans shape
  refine Proof.conjIntro ?_ (execute sites hit old cell)
  exact .conjIntro (.conjIntro (.conjLeft state) (.conjLeft (.conjRight old)))
    (.conjIntro (.conjIntro rows (.conjIntro checks (.conjRight deep)))
      (.conjIntro (.conjLeft deep) (.conjIntro yes (.conjIntro no
        (.conjIntro (.conjLeft entry) (.conjIntro (.conjLeft data)
          (.conjIntro credit (.conjIntro (Ordinary.live entry) grade))))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least.Drawing.Route.Unified.Extended.General
