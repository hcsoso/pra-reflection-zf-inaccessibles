import TimeTravelZF.BoundaryTIProvenanceFrozenWrites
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (fundedPages)
variable {M : Transfer.Funded.Model} {scanner : Program 3} {input labels tape shelf : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Cert.Vault.Special.Mixed (guarded selectLive selectZero extract)
variable {extra : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Numerical renaming numerical → nonObject
open Source.Quote Library.Encode Ledger
open Travel.Funding (required)

def ceiling (T : Signed.Formula) (z : Term n) :=
  Internal.lower (.numeral (Tower.grade T + 2)) (.unary .succ (required (sourceF z)))

def numericalRow (T : Signed.Formula) (z : Term n) :=
  Formula.conj (priced z) (ceiling T z)

def boundedTest (T : Signed.Formula) : Program 1 := Inputs.Test.code (numericalRow T (.var 0))

def gate (test : Program 1) (T : Signed.Formula) := broaden test (boundedTest T)

def detect (T : Signed.Formula) (z : Term n) :
    Inputs.Test.Reflects (Fin.cases z Fin.elim0) (boundedTest T) (numericalRow T z) := by
  have r := Inputs.Test.correct (Fin.cases z Fin.elim0)
    (show QuantifierFree (numericalRow T (.var (n := 1) 0)) from
      .conj (.conj (.eq _ _) (.conj (.imp (.eq _ _) .falsum)
        (.imp (.eq _ _) (.imp (.eq _ _) .falsum)))) (.eq _ _))
  simp only [numericalRow,ceiling,priced,Internal.lower,pageBalance,TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store.pageOf,
    required,sourceF,fst,snd,signs,secondGuard,nonObject,Formula.neg,hd,tl,Links.shape,
    Formula.subst,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst,Fin.cases_zero] at r
  exact r

def openRow (truth : Proof Δ (intact test T g)) (funds : Proof Δ (solvent test g))
    (hit : Proof Δ (mem g z)) : Proof Δ (prior (gate test T) z) := by
  refine Orient.split (prior test z) (passOld _ (.logical (.premise .zero))) ?_
  have e : Proof ((prior test z).neg :: Δ) (prior test z).neg := .logical (.premise .zero)
  have src := PRA.under (prior test z).neg truth
  have mem₀ := PRA.under (prior test z).neg hit
  exact passNew e (.conjIntro (lateOf src mem₀ e)
    ((detect T z).give (.conjIntro (priceAt src (PRA.under _ funds) mem₀ e)
      (missedPrice src mem₀ e (withinSelf _)))))

def start (truth : Proof Δ (intact test T g)) (funds : Proof Δ (solvent test g)) :
    Proof Δ (oldSites (gate test T) g) :=
  Entries.build (.impIntro (openRow (PRA.under _ truth) (PRA.under _ funds)
    (Color.slotMem (Inputs.available assumeEq))))

def detail (ok : Proof Δ (prior (gate test T) z))
    (miss : Proof Δ (prior test z).neg) : Proof Δ (numericalRow T z) :=
  (detect T z).take (.conjRight (.conjRight (missed ok miss)))

def forget (ok : Proof Δ (prior (gate test T) z)) :
    Proof Δ (prior (broaden test arithmeticTest) z) := by
  refine Orient.split (prior test z) (passOld _ (.logical (.premise .zero))) ?_
  have e : Proof ((prior test z).neg :: Δ) (prior test z).neg := .logical (.premise .zero)
  exact passNew e (.conjIntro (.conjLeft (.conjRight (missed (PRA.under _ ok) e)))
    ((pricing z).give (.conjLeft (detail (PRA.under _ ok) e))))

def reference {bound : Term n}
    (sites : Proof Δ (oldSites (gate test T) g)) (hit : Proof Δ (pointsTo g bound f t r))
    (miss : Proof Δ (prior test (Links.target t r)).neg)
    (budget : Proof Δ (Internal.lower N (.numeral (Tower.grade T + 2)))) :
    Proof Δ (Internal.lower N (required (sourceF r))) := by
  have info := detail (Entries.get sites (.conjLeft (.conjRight hit))) miss
  have same : Proof Δ (.eq (sourceF (Links.target t r)) (sourceF r)) :=
    Annotation.head (Annotation.tail (.refl (Links.target t r)))
  exact replaceBound (.refl _) (mapOne .succ (mapOne gradeCode same))
    (withinPrev (extendBound budget (.conjRight info)))

end Frozen

end TimeTravelZF.Inaccessible.Induction.Provenance
