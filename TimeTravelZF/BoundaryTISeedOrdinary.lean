import TimeTravelZF.BoundaryTIProvenanceFullMaximal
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
open TimeTravelZF.Inaccessible.Induction.Provenance renaming room → gradeRoom
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected renaming localSite → mountedSite

def ordinaryAt (M : Funded.Model) (scanner : Program 3) (k : Nat) (a : Term n)
    (src : Row n) (labels tape pc x w : Term n) (B : Base n) :=
  let cfg := header (M.input k a)
  let tab := compiledTable (M.program k) a
  Formula.conj (History.ready k cfg src)
    (.conj (gradeRoom M.sentence cfg)
    (.conj (carriedAt M scanner a k cfg src tab labels tape B.log B.shelf)
    (.conj (intact (priorGate M k) M.sentence B.log)
    (.conj (solvent (priorGate M k) B.log)
    (.conj (rows k cfg.budget tab src.log src.board B.log labels tape w B.ctx B.xs B.cs)
      (mountedSite M k scanner a tab pc x w B.ctx src))))))

def roomAt (M : Funded.Model) (k : Nat) (a : Term n) :
    Proof Δ (gradeRoom M.sentence (header (M.input k a))) := by
  have h := extendBound (M.room (Δ := Δ) k a)
    (extendBound (fitOfGap (.refl _)) (fitOfGap (addComm _ _)))
  have e := readRoot (Δ := Δ) k (.unary (M.fuel k) a) a
  exact replaceBound e.budget.symmEq (.refl _) (withinNext (withinNext (withinNext h)))

def ordinaryStart (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :=
  let M := Funded.model T ok
  let a := Funded.term k T ok
  let pol := initialPolicy M run reply k
  let g := M.input k a
  let src := Batch.Mixed.now k pol g .zero
  Formula.conj (.eq (.binary (game k).legal (header g).budget src.tape) .one)
    (ordinaryAt M (Volume.controller k T ok) k a src (Labels.initial k pol g)
      Journal.blanks .zero (M.tree k a) emptyFrame (baseAt k T ok))

def enterOrdinary (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m)
    {Γ : List (Formula (m+1))} (h : Proof Γ (controller k run reply T ok)) :
    Proof Γ (ordinaryStart k run reply T ok) := by
  let M := Funded.model T ok
  let a := Funded.term k T ok
  let pol := initialPolicy M run reply k
  have safe := Batch.Mixed.beginSafe (Δ := Γ) k pol (.unary (M.fuel k) a) a
  have auth := Proof.conjLeft h
  have core := Proof.conjRight (Proof.conjLeft auth)
  exact .conjIntro (Permanent.legal (.conjLeft (.conjLeft safe)))
    (.conjIntro (.conjLeft safe) (.conjIntro (roomAt M k a)
      (.conjIntro (.conjIntro (physicalRoot M pol k a) (cargoRoot k run reply T ok h))
      (.conjIntro (.conjRight auth) (.conjIntro (.conjLeft (.conjRight h)) core)))))

def ordinaryInPRA (k : Nat) (run reply : Program 3) (T : Signed.Formula) (ok : T.arity ≤ m) :
    Proof [] (Formula.close (m+1)
      (.imp (Theory.premise k m T) (.imp (NumberTerms.formula (Reflection.variables m) T).neg
        (ordinaryStart k run reply T ok)))) :=
  Proof.close (.impIntro (.impIntro (enterOrdinary k run reply T ok
    (controllerStart k run reply T ok (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
