import TimeTravelZF.BoundaryTIProvenancePair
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

def advancePair (k : Nat) (cfg : Header n) (src : Row n) := Roofs.write k cfg src .one

def changed (k : Nat) (cfg : Header n) (src : Row n) :=
  let dst := advancePair k cfg src
  Formula.conj (History.ready k cfg dst)
    (.conj (.eq (.binary (game k).legal cfg.budget dst.tape) .one)
      (.eq (.binary Inaccessible.proper src.tape dst.tape) .one))

def progress (old : Proof Δ (History.ready k cfg src))
    (credit : Proof Δ (nonzeroTerm (Frame.fuel src.board))) :
    Proof Δ (changed k cfg src) := by
  have current := Roofs.execute .one old credit
  exact .conjIntro current (.conjIntro (Permanent.legal (.conjLeft current))
    (properSnoc src.tape (Source.cell Action.draw.tag (Series.Dynamic.batchCode .one))))

def landing (k : Nat) (cfg : Header n) (src : Row n) (tab g : Term n) :=
  let dst := advancePair k cfg src
  siteAt k cfg.budget tab dst.log dst.board g

def issuedPair (k : Nat) (cfg : Header n) (src : Row n) :=
  allocated k cfg.budget src.log src.board

def stage (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n) (src : Row n)
    (tab g u f x c a l : Term n) :=
  let G := landing k cfg src tab g
  Formula.conj (changed k cfg src)
    (.conj (fundedPair test T G (issuedPair k cfg src) g) (transit G u f x c a l))

def launch (old : Proof Δ (History.ready k cfg src))
    (credit : Proof Δ (nonzeroTerm (Frame.fuel src.board)))
    (pin : Proof Δ (.eq (pointer src.board) .zero))
    (wide : Proof Δ (Internal.lower (width k src.board) .one))
    (budget : Proof Δ (Internal.lower cfg.budget (.numeral (Tower.grade T+2))))
    (savedRows : Proof Δ (intact test T g))
    (args : Proof Δ (moving k cfg.budget tab src.log src.board g u f x c a l)) :
    Proof Δ (stage test T k cfg src tab g u f x c a l) :=
  .conjIntro (progress old credit) (.conjIntro
    (.conjIntro savedRows (.conjIntro budget (allocate cfg.budget tab src.log g pin wide)))
    (transitPair args))

end TimeTravelZF.Inaccessible.Induction.Provenance
