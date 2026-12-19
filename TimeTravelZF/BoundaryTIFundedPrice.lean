import TimeTravelZF.BoundaryTIFundedSite
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Funded
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction.Permanent
open Deduction.Permanent.Merge.Reserve.History
open Generate Generate.Command Generate.Command.Launch
open Travel.Funding (depth demand required)
open NumericBridge (Tower.grade)
variable {n k m : Nat} {Δ : List (Formula n)} {A : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded
open TreeScan.ClosedUse (form)
open Aux.Replay (sourceGrade)

def fee (M : Model) {n : Nat} {Δ : List (Formula n)} (r : Request) (j : Nat) (a : Term n) :
    Proof Δ (Internal.lower (header (M.input (j+1) a)).budget
      (.unary .succ (required (form r.body)))) := by
  have cut := withinPrev (M.tower (Δ := Δ) j a)
  have lower := Proof.conjLeft (quoteRank (Δ := Δ) (Theory.Compile.assumption j))
  have upper := Proof.conjRight (quoteRank (Δ := Δ) r.body)
  have room := Raise.numeralLe (Δ := Δ) (n := n) _ _ (Nat.le_trans r.cost (assumptionFloor j))
  exact extendBound cut (incBound (extendBound lower (extendBound room (incBound upper))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Funded
