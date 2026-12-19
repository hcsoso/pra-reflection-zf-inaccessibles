import TimeTravelZF.BoundaryTIProvenanceReserve
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open ProofTree ProofTree.Depth Ledger Inputs Inputs.Archive Inputs.Archive.Links
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Travel (snoc)
open TimeTravelZF.Inaccessible.Induction.Transfer
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b log labels tape y f x c ctx xs cs z u l a d shelf : Term n}

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Position)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.price)
open Travel.Funding (required)
open ObjectWalk (DiagonalRead.accepts)
variable {T : Signed.Formula} {ts : List (Term n)}

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded renaming anchors → seedPair
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming rootFor → rootData, combined → priorGate
open Reindex (emptyFrame compiledTable)

open TimeTravelZF.Inaccessible.Induction.Provenance (intact importRows)
open Arithmetic.Stopping
variable {m : Nat}


open TimeTravelZF.Inaccessible.Induction.Provenance (solvent priorFunds deposit upperPrice)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.grade)

def previousFunds (M : Funded.Model) (run reply : Program 3) (k : Nat) (a : Term n) :
    Proof Δ (solvent (priorGate M k) (initialBase M a k).log) := by
  cases k with
  | zero => exact TimeTravelZF.Inaccessible.Induction.Stored.empty _
  | succ j =>
    have data := rootData (Δ := Δ) M run reply j a
    have fields := Proof.conjLeft (Proof.conjLeft (Proof.conjRight data))
    exact priorFunds (.conjLeft (.conjRight (.conjRight (.conjRight fields))))

def rootBalance (M : Funded.Model) (k : Nat) (a : Term n) :
    Proof Δ (Internal.lower (Frame.fuel (priorBoard k (M.input k a)))
      (.numeral (Tower.grade M.sentence + 3))) := by
  let g := M.input k a
  let h := header g
  have saved := batchControl (Δ := Δ) k h.budget h.archive h.base h.height 3
  have base : Proof Δ (.eq (controls h.base) (pair (.unary .succ (fuel0 g)) (pin0 g))) :=
    controlEq (.refl _)
  have entry := readRoot (Δ := Δ) k (.unary (M.fuel k) a) a
  have e := (leftField (saved.eqTrans base)).eqTrans (mapOne .succ entry.fuel)
  have room := extendBound (M.room (Δ := Δ) k a)
    (extendBound (fitOfGap (.refl _)) (fitOfGap (addComm _ _)))
  exact replaceBound e.symmEq (.refl _) (incBound room)

def savedFunds (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m)
    {Γ : List (Formula (m+1))} :
    Proof Γ (solvent (priorGate (Funded.model T ok) k) (baseAt k T ok).log) := by
  let M := Funded.model T ok
  let a := Funded.term k T ok
  let g := M.input k a
  have room := rootBalance (Δ := Γ) M k a
  exact deposit (previousFunds M run reply k a) 11 k (header g).budget (keyAtRoot k g)
    (marker k g) (tickAt k g 2) (tickAt k g 3) emptyFrame
    (upperPrice (A := T) (Specialize.staticShape _ _ _) (withinPrev (withinPrev room)))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
