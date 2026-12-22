import TimeTravelZF.CertificateSessionMinimumSeedCargoFilter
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

open Arithmetic.Certificate.Uniform.Fields
open TimeTravelZF.Inaccessible.Induction.NumericBridge

def records (k : Nat) (c a table log shelf : Term n) :=
  let g := Launch.root k c a
  let src := Batch.Mixed.now k (.zero 3) g .zero
  Journal.filed k (.zero 3) a (header g).budget table
    src.log (Labels.initial k (.zero 3) g) Journal.blanks log shelf

def appendService (j i : Nat) (r : Request) (c a table log shelf : Term n)
    (old : Proof Δ (records (j+1) c a table log shelf)) :
    Proof Δ (records (j+1) c a table
      (Journal.put j i r (Launch.root (j+1) c a) log) (snoc shelf .zero)) := by
  have data := seedPair (Δ := Δ) (j+1) (.zero 3) c a
  have link := ChoiceBatch.unpack (Proof.conjLeft data)
  have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight data)))
  exact Journal.add r.large _ _ (Journal.slotFrame j i) (ClosedUse.form r.body) link.past clock old

def registerAll (j h : Nat) (c a table : Term n) :
    Proof Δ (records (j+1) c a table
      (Journal.book j (Launch.root (j+1) c a) h) (Journal.cells h)) := by
  match h with
  | 0 => exact Journal.nil _ _ _ _ _ _ _ _
  | i+1 =>
    have step : Proof Δ _ := registerAll j i c a table
    exact appendService j i .collection c a table _ _
      (appendService j i .roofs c a table _ _ step)
termination_by structural h

def registerBase (k : Nat) (c a table : Term n) :
    let B := SeedInput.prior k (Launch.root k c a)
    Proof Δ (records k c a table B.log B.shelf) := by
  cases k with
  | zero => exact Journal.nil _ _ _ _ _ _ _ _
  | succ j =>
    let g := Launch.root (j+1) c a
    change Proof Δ (records (j+1) c a table
      (Loaded.read g (Journal.plan j).log) (Loaded.read g (Journal.cells (j+1))))
    rw [Journal.logEq,Journal.readCells]
    exact registerAll _ _ _ _ _

def registerRoot (k : Nat) (c a table f : Term n) :
    let g := Launch.root k c a
    let B := (SeedInput.prior k g).append k g f
    Proof Δ (records k c a table B.log B.shelf) :=
  ArithmeticSeed.file (seedPair k (.zero 3) c a) (registerBase k c a table) f

def tapeSize (k : Nat) (policy : Program 3) (c a : Term n) :
    let r := Batch.Mixed.now k policy (Launch.root k c a) .zero
    Proof Δ (.eq (size (padLabels .zero 7)) (size r.log)) := by
  have bound := Proof.conjLeft (align (Δ := Δ) k policy c a)
  have seven := Labels.padded (Δ := Δ) (labels := .zero) (p := .zero) 7 (.refl _)
  have count (d : Nat) : Proof Δ (.eq (Ordinary.bump d (size .zero)) (.numeral d)) := by
    induction d with
    | zero => exact sizeNil
    | succ d ih => exact mapOne .succ ih
  exact (seven.eqTrans (count 7)).eqTrans (bound.eqTrans (Start.tagSize 4)).symmEq
def pages (k : Nat) (c a table log : Term n) :
    let g := Launch.root k c a
    let src := Batch.Mixed.now k (.zero 3) g .zero
    fundedPages k (Labels.initial k (.zero 3) g) Journal.blanks (header g).budget src.log table log
      |> Proof Δ := by
  let g := Launch.root k c a
  let src := Batch.Mixed.now k (.zero 3) g .zero
  let tags := Labels.initial k (.zero 3) g
  have bank : Proof Δ (MobilePair.Bank.valid k tags Journal.blanks (header g).budget src.log
      table log) := Start.blanks 7 (MobilePair.Bank.encode (MobilePair.Bank.blankRow _ _ _ _ _ _ _))
  have matched : Proof Δ (Seal.Match.valid tags Journal.blanks (header g).budget) :=
    Start.blanks 7 (Seal.Match.emptyRow _ _)
  exact .conjIntro (Labels.initializeSize _) (.conjIntro (.conjIntro (tapeSize k (.zero 3) c a)
    (.conjIntro bank matched)) (Start.reserves k 7))

end BaseProof
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
