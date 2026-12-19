import TimeTravelZF.BoundaryTIProvenanceArrival
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.execute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (Initial.physicalPair)
open Stopping
variable {k : Nat} {N p b a l r : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.write Roofs.tick)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (Header Row ready)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (Command.pointer)
variable {tab : Term n} {cfg : Header n} {src : Row n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch
open Deduction Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (pageFuel)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (Loaded.quoteRank)
open Nested.Shelf.Store (pageOf)
open Travel.Funding (required)
variable {v q : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected (identifyPage)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Service.mode Service.large Service.Regular.clear)
open Nested.Shelf (note)
open Cert.Vault.Special.Support.Check (which)
open TreeScan.Travel.Grid
open Nested.Shelf (levelAt amountAt historyA historyB)
open Travel.Inputs.Annotation (keyDot markDot)
open History.Insertion (callRow recallReady)
open ProofTree.Move (proofAt)

def copyAt (k : Nat) (cfg : Header n) (c l : Term n) :=
  Nested.Right.run k (pivot c) (packetAt cfg c) l

def incoming (G : Tower.Site n) (u f a l c : Term n) :=
  inputAt G u f a l (address c)

def carried (k : Nat) (cfg : Header n) (src : Row n) (tab g u f c l : Term n) :=
  let dst := targetRow k cfg src c
  let r := copyAt k cfg c l
  incoming (siteAt k cfg.budget tab dst.log dst.board g)
    (Nested.Right.moved k (pivot c) u) f (proofAt r) r c

def ferry (cfg : Header n)
    (call : Proof Δ (returning k cfg.budget tab g src u f x c))
    (tree : Proof Δ (Nested.archived k cfg.budget tab src.log src.board g (size g) u f a l))
    (deep : Proof Δ (Deep.ok l)) :
    Proof Δ (carried k cfg src tab g u f c l) := by
  have link := Proof.conjRight (atDestination (G := siteAt k cfg.budget tab src.log src.board g) call)
  have num := Proof.conjRight (Nested.Right.projections (Δ := Δ) k (pivot c) u)
  have eq := (mapTwo (Partial.Walk.run true) (Proof.refl f) num).eqTrans (Proof.conjRight link)
  let z := Cert.pointer c
  let s := receiver c
  have moved := Nested.Right.copyTreeInPRA (pivot c)
    (Merge.dot (levelAt z) .one (Nested.Shelf.first z) (amountAt z) (historyA z))
    (Merge.dot (levelAt z) .one (Nested.Shelf.second z) (amountAt z) (historyB z))
    (Merge.dot (levelAt z) .one (Nested.Shelf.first z) cfg.budget (indices (Annotation.origin s)))
    (Annotation.origin s) (markDot s) tree (returnCap cfg call)
  exact .conjIntro moved (.conjIntro
    (Nested.Right.ArithmeticCopy.copy (pivot c) (packetAt cfg c) tree deep)
    (.conjIntro (.conjLeft link) eq))

def enabledAt (k : Nat) (cfg : Header n) (src : Row n) (c : Term n) (A : Signed.Formula) :=
  let dst := targetRow k cfg src c
  Formula.conj (arrival k cfg src c)
    (.conj (.eq (pointer dst.board) .zero)
      (.conj (Internal.lower (width k dst.board) .one)
        (Internal.lower (Frame.fuel dst.board) (.numeral (Tower.grade A + 1)))))

def awaken (old : Proof Δ (History.ready k cfg src))
    (grade : Proof Δ (.eq src.grade .one))
    (call : Proof Δ (returning k cfg.budget tab g src u f x c))
    (cost : Proof Δ (solvent test g))
    (miss : Proof Δ (prior test (address c)).neg)
    (keyOk : Proof Δ (selected c i)) (h : Proof Δ (claim A (address c))) :
    Proof Δ (enabledAt k cfg src c A) := by
  have atRow := atDestination (G := siteAt k cfg.budget tab src.log src.board g) call
  have paid := recoverBalance cost (.conjLeft atRow) miss h
  let q := packetAt cfg c
  exact .conjIntro (travel old grade call)
    (.conjIntro (restoredPin q call keyOk) (.conjIntro (restoredWidth q call)
      (restoredFuel q call paid)))

end TimeTravelZF.Inaccessible.Induction.Provenance
