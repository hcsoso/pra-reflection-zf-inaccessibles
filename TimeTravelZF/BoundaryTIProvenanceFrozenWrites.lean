import TimeTravelZF.BoundaryTIProvenanceFrozenEntry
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
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Service.minimumMode Service.mode)

def pointer (t r : Term n) :
    Proof Δ (.eq (addressOf (Links.target t r)) (Annotation.left t)) := by
  have site := Annotation.head (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) (Links.target t r))))
  exact Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail site)))

def tag (t r : Term n) :
    Proof Δ (.eq (key (Links.target t r)) (Cert.Vault.Special.Support.Check.which (Annotation.frame t))) :=
  mapOne .leftCode (mapOne .pred (mapOne .leftCode (.conjLeft (fieldsAt (.refl _)))))

def fresh (r : Term n) (old : Proof Δ (filteredAt base g))
    (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (filteredAt base (Travel.snoc g (Links.target t r))) :=
  maskFresh old (liveEq (pointer t r).symmEq nz)

def low {m : Nat} (le : m ≤ 10) (h : Proof Δ (Internal.lower (.numeral m) (.numeral 11))) :
    Proof Δ .falsum := by
  have e := extendBound (Raise.numeralLe m 10 le) h
  iterate 10 replace e := Inst.strip e
  exact .impElim (.succNotZero .zero) (endFit e)

def highMode {r : Term n} (e : Proof Δ (late (Links.target t r))) :
    Proof Δ (Internal.lower (Service.mode t) (.numeral 11)) := by
  have bound := replaceBound (tag t r) (.refl _) e
  have nz : Proof Δ (nonzeroTerm (Cert.Vault.Special.Support.Check.which (Annotation.frame t))) :=
    .impIntro (low (m := 0) (by decide) (replaceBound assumeEq
      (.refl _) (PRA.under _ bound)))
  exact replaceBound (selectLive _ _ nz).symmEq (.refl _) bound

def service {m : Nat} (le : m ≤ 10) (r : Term n) (old : Proof Δ (filteredAt base g))
    (kind : Proof Δ (.eq (Service.mode t) (.numeral m))) :
    Proof Δ (filteredAt base (Travel.snoc g (Links.target t r))) :=
  maskService old (.impIntro (low le (replaceBound (PRA.under _ kind)
    (.refl _) (highMode (.logical (.premise .zero))))))

def disjoint (ok : Proof Δ (prior (broaden test arithmeticTest) z))
    (miss : Proof Δ (prior test z).neg) : Proof Δ (priced z) :=
  (pricing z).take (.conjRight (.conjRight (missed ok miss)))

def noObject (ok : Proof Δ (prior (broaden test arithmeticTest) z))
    (shape : Proof Δ (.eq (sourceF z) (tagTerm 10 x))) : Proof Δ (prior test z) := by
  refine Orient.split (prior test z) (.logical (.premise .zero)) ?_
  have p := disjoint (PRA.under (prior test z).neg ok) (.logical (.premise .zero))
  exact .absurd (.impElim (.conjLeft (.conjRight p))
    (PRA.under _ ((mapOne .leftCode (mapOne .pred shape)).eqTrans (headEq _ _))))

def noNegObject (ok : Proof Δ (prior (broaden test arithmeticTest) z))
    (shape : Proof Δ (.eq (sourceF z) (Exit.neg (tagTerm 10 x)))) :
    Proof Δ (prior test z) := by
  refine Orient.split (prior test z) (.logical (.premise .zero)) ?_
  have p := disjoint (PRA.under (prior test z).neg ok) (.logical (.premise .zero))
  have e := (mapOne .rightCode (mapOne .pred (mapOne _ shape))).eqTrans (Links.negShape _)
  have child := (mapOne .leftCode (mapOne .pred e)).eqTrans ((Links.headShape _).eqTrans (headEq _ _))
  have main := (mapOne .leftCode (mapOne .pred shape)).eqTrans (headEq _ _)
  exact .absurd (.impElim (.impElim (.conjRight (.conjRight p)) (PRA.under _ main))
    (PRA.under _ child))

end Frozen

end TimeTravelZF.Inaccessible.Induction.Provenance
