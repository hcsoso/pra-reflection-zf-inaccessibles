import TimeTravelZF.BoundaryTISeedFilter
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

open Permit (PageTest.holds)
open TimeTravelZF.Inaccessible.Induction.NumericBridge
open Permit
variable {G : Tower.Site n} {D : Tower.PairData n}

def margin (M : Funded.Model) (k : Nat) (a : Term n) :
    Proof Δ (Internal.lower (Frame.fuel (priorBoard k (M.input k a))) (.numeral 4)) := by
  let g := M.input k a
  let h := header g
  let x := M.tree k a
  have saved := batchControl (Δ := Δ) k h.budget h.archive h.base h.height 3
  have base : Proof Δ (.eq (controls h.base) (pair (.unary .succ (fuel0 g)) (pin0 g))) :=
    controlEq (.refl _)
  have paid := (readRoot (Δ := Δ) k (.unary (M.fuel k) a) a).fuel.eqTrans (M.fuelEq k a)
  have lower := Ordinary.initial (Δ := Δ) (Travel.Funding.depth x) (M.extra k x)
  have bound := Ordinary.liftBy 3 (fitOfGap (Δ := Δ)
    (zeroAdd (Ordinary.bump 2 (Ordinary.need (Travel.Funding.depth x)))))
  have full := replaceBound paid.symmEq (.refl _) (extendBound lower bound)
  exact replaceBound (leftField (saved.eqTrans base)).symmEq (.refl _) (incBound full)

def filtersAt (M : Funded.Model) (pol : Program 3) (k : Nat) (a log : Term n) :=
  let g := M.input k a
  let src := Batch.Mixed.now k pol g .zero
  filtered k (header g).budget src.log src.board (Labels.initial k pol g) log

def checkService (M : Funded.Model) (pol : Program 3) (j i : Nat)
    (q : Request) (a log : Term n) (le : i ≤ j)
    (old : Proof Δ (filtersAt M pol (j+1) a log)) :
    Proof Δ (filtersAt M pol (j+1) a (Journal.put j i q (M.input (j+1) a) log)) := by
  have data := seedPair (Δ := Δ) M (j+1) pol a
  have link := ChoiceBatch.unpack (Proof.conjLeft data)
  have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  exact .conjIntro (leaveSets q.large _ _ _ _ _ _ _ (.conjLeft old))
    (Collect.initialEntry q _ _ (Journal.slotFrame j i) (envAt _ _ _ le)
      (.conjLeft (.conjRight data)) link.past clock (margin M _ _) (.conjRight old))

def checkAll (M : Funded.Model) (pol : Program 3) (j h : Nat) (a : Term n) (le : h ≤ j+1) :
    Proof Δ (filtersAt M pol (j+1) a (Journal.book j (M.input (j+1) a) h)) := by
  match h with
  | 0 => exact .conjIntro (SetLog.initial _ _ _) (PageTest.empty _ _ _)
  | i+1 =>
    exact checkService M pol j i .collection a _ (by omega)
      (checkService M pol j i .roofs a _ (by omega) (checkAll M pol j i a (by omega)))
termination_by structural h

def checkBase (M : Funded.Model) (pol : Program 3) (k : Nat) (a : Term n) :
    Proof Δ (filtersAt M pol k a (initialBase M a k).log) := by
  cases k with
  | zero => exact .conjIntro (SetLog.initial _ _ _) (PageTest.empty _ _ _)
  | succ j =>
    change Proof Δ (filtersAt M pol (j+1) a (Loaded.read (M.input (j+1) a) (Journal.plan j).log))
    rw [Journal.logEq]
    exact checkAll _ _ _ _ _ (Nat.le_refl _)

def checkSeed (M : Funded.Model) (pol : Program 3) (k : Nat) (a f : Term n) :
    Proof Δ (filtersAt M pol k a ((initialBase M a k).append k (M.input k a) f).log) :=
  filterOne (m₀ := 10) (by decide) _ _ _ _ _ emptyFrame f (checkBase M pol k a)

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
