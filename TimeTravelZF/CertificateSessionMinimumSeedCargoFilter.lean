import TimeTravelZF.CertificateSessionMinimumSeedCargoPair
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


open History.Generate History.Generate.Command.Launch
open Reindex (emptyFrame compiledTable)
namespace BaseProof

open Permit
open TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic.Certificate.Uniform.Fields

def margin (k : Nat) (a : Term n) (cash : Proof Δ (Internal.lower c (.numeral 35))) :
    Proof Δ (Internal.lower (Frame.fuel (priorBoard k (Launch.root k c a))) (.numeral 4)) := by
  let g := Launch.root k c a
  let h := header g
  have saved := batchControl (Δ := Δ) k h.budget h.archive h.base h.height 3
  have base : Proof Δ (.eq (controls h.base) (pair (.unary .succ (fuel0 g)) (pin0 g))) :=
    controlEq (.refl _)
  have paid := (readRoot (Δ := Δ) k c a).fuel
  have full := replaceBound paid.symmEq (.refl _) (extendBound cash (Raise.numeralLe 3 35 (by decide)))
  exact replaceBound (leftField (saved.eqTrans base)).symmEq (.refl _) (incBound full)

def filters (k : Nat) (c a log : Term n) :=
  let g := Launch.root k c a
  let src := Batch.Mixed.now k (.zero 3) g .zero
  filtered k (header g).budget src.log src.board (Labels.initial k (.zero 3) g) log

def checkService (j i : Nat) (q : Request) (a log : Term n) (le : i ≤ j)
    (cash : Proof Δ (Internal.lower c (.numeral 35))) (old : Proof Δ (filters (j+1) c a log)) :
    Proof Δ (filters (j+1) c a (Journal.put j i q (Launch.root (j+1) c a) log)) := by
  have data := seedPair (Δ := Δ) (j+1) (.zero 3) c a
  have link := ChoiceBatch.unpack (Proof.conjLeft data)
  have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  exact .conjIntro (leaveSets q.large _ _ _ _ _ _ _ (.conjLeft old))
    (Collect.initialEntry q _ _ (Journal.slotFrame j i) (envAt _ _ _ le)
      (.conjLeft (.conjRight data)) link.past clock (margin _ _ cash) (.conjRight old))

def checkAll (j h : Nat) (a : Term n) (le : h ≤ j+1) (cash : Proof Δ (Internal.lower c (.numeral 35))) :
    Proof Δ (filters (j+1) c a (Journal.book j (Launch.root (j+1) c a) h)) := by
  match h with
  | 0 => exact .conjIntro (SetLog.initial _ _ _) (PageTest.empty _ _ _)
  | i+1 =>
    exact checkService j i .collection a _ (by omega) cash
      (checkService j i .roofs a _ (by omega) cash (checkAll j i a (by omega) cash))
termination_by structural h

def checkBase (k : Nat) (a : Term n) (cash : Proof Δ (Internal.lower c (.numeral 35))) :
    Proof Δ (filters k c a (SeedInput.prior k (Launch.root k c a)).log) := by
  cases k with
  | zero => exact .conjIntro (SetLog.initial _ _ _) (PageTest.empty _ _ _)
  | succ j =>
    change Proof Δ (filters (j+1) c a (Loaded.read (Launch.root (j+1) c a) (Journal.plan j).log))
    rw [Journal.logEq]
    exact checkAll _ _ _ (Nat.le_refl _) cash

def checkSeed (k : Nat) (a f : Term n) (cash : Proof Δ (Internal.lower c (.numeral 35))) :
    let g := Launch.root k c a
    Proof Δ (filters k c a ((SeedInput.prior k g).append k g f).log) :=
  filterOne (m₀ := 10) (by decide) _ _ _ _ _ emptyFrame f (checkBase k a cash)

end BaseProof
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
