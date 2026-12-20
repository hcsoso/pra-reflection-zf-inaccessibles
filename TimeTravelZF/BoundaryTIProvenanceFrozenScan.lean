import TimeTravelZF.BoundaryTIProvenanceRestartStructural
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
namespace Frozen
variable {P : Formula 1} {base : Term n}

def allowed (test : Program 1) (z base : Term n) :=
  Formula.imp (prior test z).neg (mem base z)

def code (test : Program 1) : Program 2 :=
  Inputs.Test.code (allowed test (.var 0) (.var 1))

def scan (test : Program 1) (base g : Term n) :=
  Entries.allAt (code test) g base

def reflects (test : Program 1) (z base : Term n) :
    Inputs.Test.Reflects (Fin.cases z (Fin.cases base Fin.elim0))
      (code test) (allowed test z base) := by
  have r := Inputs.Test.correct (Fin.cases z (Fin.cases base Fin.elim0))
    (show QuantifierFree (allowed test (.var (n := 2) 0) (.var 1)) from
      .imp (.imp (.eq _ _) .falsum) (.eq _ _))
  simp only [allowed,prior,Formula.neg,mem,Formula.subst,Term.subst_binary,Term.subst_zero,
    Term.subst_one,Term.subst,Fin.cases_zero] at r
  exact r

def initial (test : Program 1) (base : Term n) : Proof Δ (scan test base base) := by
  unfold scan
  refine Entries.build (.impIntro ?_)
  exact (reflects _ _ _).give (.impIntro (PRA.under _ (Color.slotMem (Inputs.available assumeEq))))

def add (old : Proof Δ (scan test base g)) (pass : Proof Δ (prior test z)) :
    Proof Δ (scan test base (Travel.snoc g z)) :=
  Entries.append old ((reflects _ _ _).give
    (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ pass)))))

def lookup (old : Proof Δ (scan test base g)) (hit : Proof Δ (mem g z))
    (miss : Proof Δ (prior test z).neg) : Proof Δ (mem base z) :=
  .impElim ((reflects test z base).take (Entries.get old (Reindex.search hit))) miss

end Frozen

end TimeTravelZF.Inaccessible.Induction.Provenance
