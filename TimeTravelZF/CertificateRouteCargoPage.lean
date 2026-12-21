import TimeTravelZF.CertificateRouteUseTrip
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

open TimeTravelZF.Inaccessible.Induction.NumericBridge
open TimeTravelZF.Inaccessible.Induction.Provenance (siteAt)
open Travel (slot)
open Cert.Vault.Special
open Target (savedPage)
variable {J : Formula n} {P B : Term n}


open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (cargoAt)

/-- The journal stays unchanged during the two draws. Its internal formula is arbitrary. -/
def setJournal (J : Formula n) : Formula n → Formula n
  | .conj (.conj h (.conj _ t)) u => .conj (.conj h (.conj J t)) u
  | A => A

def cargoWith (J : Formula n) (k : Nat) (N table p b labels tape log shelf : Term n) :=
  setJournal J (cargoAt (.zero 1) (.zero 3) .zero k N table p b labels tape log shelf)

def pageWith (v B : Term n) (eq : Proof Δ (.eq P (savedPage p v)))
    (pos : Proof Δ (Inputs.inRange p .zero)) (id : Proof Δ (Identity.archive k p))
    (old : Proof Δ (cargoWith J k N table p b labels tape log shelf)) :
    Proof Δ (cargoWith J k N table P B (snoc labels .zero) (snoc tape .zero) log shelf) := by
  have files := Proof.conjLeft old
  have data := Proof.conjLeft files
  have store := Proof.conjLeft data
  have book := Proof.conjLeft (Proof.conjRight data)
  have more := Proof.conjRight files
  have tail := Proof.conjRight old
  have safe := Proof.conjLeft tail
  have funds := Proof.conjRight tail
  have len := Proof.conjLeft funds
  have ext : ∀ {A : Formula n} {j x : Term n}, Proof (A :: Δ) (Travel.slot p j x) →
      Proof (A :: Δ) (Travel.slot P j x) :=
    fun {A j x} h => (mapTwo Lists.lookup (PRA.under A eq) (.refl j)).eqTrans
      (Travel.Birth.old (Source.cell v .zero) h)
  have tags : Ledger.Extends (rise labels) (rise (snoc labels .zero)) := Ticket.extendOne _ _
  have cells : Ledger.Extends (rise tape) (rise (snoc tape .zero)) := Ticket.extendOne _ _
  have next := Vault.grow ext tags len id store book cells (Vault.longer _ _)
    (Proof.conjLeft (Proof.conjRight more))
  have sets := relabelSets v (.refl _) (Proof.conjLeft safe)
  have pushed : Proof Δ (SetLog.valid N (snapshot k (savedPage p v) B) (snoc labels .zero) log) :=
    SetLog.advance (fun hit => Preserve.oldPage B hit) (fun hit => Travel.Birth.keep .zero hit) sets
  exact .conjIntro (.conjIntro (.conjIntro (Store.relocate eq (Store.growArchive v store))
    (.conjIntro (Book.grow ext tags len id store book) (.conjRight (.conjRight data))))
    (.conjIntro (.conjLeft more) (.conjIntro next (.conjRight (.conjRight more)))))
    (.conjIntro (.conjIntro (relabelSets B eq pushed) (Permit.PageTest.grow ext store (.conjRight safe)))
      (SetBirth.move eq (SetBirth.blank v .zero pos id funds)))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
