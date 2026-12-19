import TimeTravelZF.BoundaryTISeedCargo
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
variable {M : Funded.Model} {P B : Term n}

open Target (savedPage)
open TimeTravelZF.Inaccessible.Induction.Provenance (advancePair targetRow nextRow)
variable {cfg : Header n} {src : Row n}

def cargoPair (state : Proof Δ (Identity.state k p b)) (pos : Proof Δ (Inputs.inRange p .zero))
    (old : Proof Δ (cargo M scanner a k N table p b labels tape log shelf)) :
    Proof Δ (cargo M scanner a k N table (Series.Dynamic.pagesAt k N p (debit b) .one)
      (Series.Dynamic.boardAt k N p (debit b) .one) (padLabels labels 2)
      (padLabels tape 2) log shelf) := by
  let v := debit b
  let q := savedPage p v
  let t := Series.Dynamic.boardAt k N p v .zero
  have first := cargoPage v t (.refl q) pos (Proof.conjRight state) old
  have eq := (Series.Dynamic.nextPages k N p v .zero (Δ := Δ)).eqTrans
    (mapTwo Lists.append (Series.Dynamic.initialPages k N p v) (.refl _))
  exact cargoPage t _ eq (Clocked.appended _ _) (Identity.store (Prefix.Check.debitState state)) first

def cargoTravel (cfg : Header n) (src : Row n) (c : Term n)
    (old : Proof Δ (cargo M scanner a k cfg.budget table src.log src.board labels tape log shelf)) :
    let dst := targetRow k cfg src c
    Proof Δ (cargo M scanner a k cfg.budget table dst.log dst.board labels tape log shelf) :=
  .conjIntro (.conjLeft old) (.conjIntro
    (.conjIntro (relabelSets _ (.refl _) (.conjLeft (.conjLeft (.conjRight old))))
      (.conjRight (.conjLeft (.conjRight old)))) (.conjRight (.conjRight old)))

def cargoCycle (cfg : Header n) (src : Row n) (c : Term n)
    (state : Proof Δ (Identity.state k (targetRow k cfg src c).log (targetRow k cfg src c).board))
    (pos : Proof Δ (Inputs.inRange src.log .zero))
    (old : Proof Δ (cargo M scanner a k cfg.budget table src.log src.board labels tape log shelf)) :
    let dst := nextRow k cfg src c
    Proof Δ (cargo M scanner a k cfg.budget table dst.log dst.board
      (padLabels labels 2) (padLabels tape 2) log shelf) :=
  cargoPair state pos (cargoTravel cfg src c old)

def cargoRoot (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m)
    {Γ : List (Formula (m+1))} (h : Proof Γ (controller k run reply T ok)) :
    let M := Funded.model T ok
    let a := Funded.term k T ok
    let pol := initialPolicy M run reply k
    let g := M.input k a
    let B := baseAt k T ok
    let src := Batch.Mixed.now k pol g .zero
    Proof Γ (cargo M (Volume.controller k T ok) a k (header g).budget
      (compiledTable (M.program k) a) src.log src.board
      (Labels.initial k pol g) Journal.blanks B.log B.shelf) := by
  have body := Proof.conjRight (Proof.conjRight h)
  have data := Proof.conjRight body
  exact .conjIntro (.conjLeft body) (.conjIntro (.conjLeft data)
    (.conjIntro (Labels.initializeSize _) (.conjRight (.conjRight data))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
