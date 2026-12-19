import TimeTravelZF.BoundaryTISeedChecks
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

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal renaming filed → registered, add → addRecord, nil → noRecords
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming file → fileRecord
variable {scanner : Program 3}

open TimeTravelZF.Inaccessible.Induction.Provenance (solvent)
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Start renaming tapeSize → initialLength

def reservesAt (M : Funded.Model) (pol : Program 3) (k : Nat) (a log : Term n) :=
  let g := M.input k a
  let src := Batch.Mixed.now k pol g .zero
  SetBirth.funds k (Labels.initial k pol g) Journal.blanks (header g).budget src.log
    (compiledTable (M.program k) a) log

def reserveRoot (M : Funded.Model) (pol : Program 3) (k : Nat) (a : Term n)
    (h : Proof Δ (recordsAt M scanner pol k a Journal.blanks log shelf)) :
    Proof Δ (reservesAt M pol k a log) := by
  let g := M.input k a
  let src := Batch.Mixed.now k pol g .zero
  let tags := Labels.initial k pol g
  have credit := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have bank : Proof Δ (MobilePair.Bank.valid k tags Journal.blanks (header g).budget src.log
      (compiledTable (M.program k) a) log) :=
    Start.blanks 7 (MobilePair.Bank.encode (MobilePair.Bank.blankRow _ _ _ _ _ _ _))
  have matched : Proof Δ (Seal.Match.valid tags Journal.blanks (header g).budget) :=
    Start.blanks 7 (Seal.Match.emptyRow _ _)
  exact .conjIntro credit (.conjIntro (.conjIntro (initialLength M k pol a) (.conjIntro bank matched))
    (Start.reserves k 7))

def controller (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  let M := Funded.model T ok
  let a := Funded.term k T ok
  let pol := initialPolicy M run reply k
  let B := baseAt k T ok
  Formula.conj (trusted k run reply T ok)
    (.conj (solvent (priorGate M k) B.log)
    (.conj (recordsAt M (Volume.controller k T ok) pol k a Journal.blanks B.log B.shelf)
    (.conj (filtersAt M pol k a B.log) (reservesAt M pol k a B.log))))

def controllerStart (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m)
    {Γ : List (Formula (m+1))} (pr : Proof Γ (Theory.premise k m T))
    (bad : Proof Γ (NumberTerms.formula (Reflection.variables m) T).neg) :
    Proof Γ (controller k run reply T ok) := by
  let M := Funded.model T ok
  let a := Funded.term k T ok
  let pol := initialPolicy M run reply k
  let f := Specialize.actual T (Reflection.variables m)
  have recs := registerRoot (Δ := Γ) M (Volume.controller k T ok) pol k a Journal.blanks f
  exact .conjIntro (.conjIntro (prepare k run reply T ok (Volume.startAt k T ok pr bad))
    (truth k run reply T ok bad)) (.conjIntro (savedFunds k run reply T ok)
    (.conjIntro recs (.conjIntro (checkSeed M pol k a f) (reserveRoot M pol k a recs))))

def controllerInPRA (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :
    Proof [] (Formula.close (m+1)
      (.imp (Theory.premise k m T) (.imp (NumberTerms.formula (Reflection.variables m) T).neg
        (controller k run reply T ok)))) :=
  Proof.close (.impIntro (.impIntro (controllerStart k run reply T ok
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
