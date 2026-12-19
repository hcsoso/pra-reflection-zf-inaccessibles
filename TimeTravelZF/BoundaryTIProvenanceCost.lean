import TimeTravelZF.BoundaryTIProvenanceStep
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

def pageBalance (z : Term n) := fst (snd (snd (fst (pageOf z))))

def funded (test : Program 1) (z : Term n) :=
  Formula.imp (prior test z).neg (Internal.lower (pageBalance z) (required (sourceF z)))

def solvent (test : Program 1) (g : Term n) := Stored.valid (funded test (.var 0)) g

theorem atBalance (test : Program 1) (z : Term n) :
    Stored.check (funded test (.var 0)) z = funded test z := by
  simp only [Stored.check,funded,prior,Formula.neg,Internal.lower,pageBalance,pageOf,
    required,sourceF,fst,snd,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst_zero,Term.subst_unary,Term.subst]

def priorFunds (h : Proof Δ (oldSites test g)) : Proof Δ (solvent test g) := by
  refine fromScan h ?_
  intro Γ y ok
  rw [atBalance]
  exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ ok)))

def addPrior (old : Proof Δ (solvent test g)) (h : Proof Δ (prior test z)) :
    Proof Δ (solvent test (Travel.snoc g z)) := by
  refine append ?_ old
  rw [atBalance]
  exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))

def balanceAt (t r : Term n) :
    Proof Δ (.eq (pageBalance (Links.target t r)) (fst (snd (snd (Annotation.page t))))) := by
  have e := Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) (Links.target t r))))
  have h := (mapOne .leftCode (Annotation.head e)).eqTrans (pairFields.left _ _)
  exact mapOne .leftCode (mapOne .rightCode (mapOne .rightCode h))

def atStamp (j k : Nat) (N x y u a b g w f : Term n) :
    Proof Δ (.eq (pageBalance (recordAt j k N x y u a b g w f)) (Frame.fuel u)) := by
  let t := stamp j k N x y u a b w
  have e := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))
  have page := Annotation.head (Annotation.tail e)
  exact (balanceAt t (reference g f .zero .zero .zero)).eqTrans
    ((mapOne .leftCode (mapOne .rightCode (mapOne .rightCode page))).eqTrans (pageFuel k u))

def deposit (old : Proof Δ (solvent test g)) (j k : Nat) (N x y a b w : Term n)
    (room : Proof Δ (Internal.lower (Frame.fuel u) (required f))) :
    Proof Δ (solvent test (logged j k N x y u a b g w f)) := by
  refine append ?_ old
  rw [atBalance]
  have src := sourceAt (Δ := Δ) j k N x y u a b g w f
  have eq := atStamp (Δ := Δ) j k N x y u a b g w f
  exact .impIntro (PRA.under _ (replaceBound eq.symmEq
    (mapOne .succ (mapOne gradeCode src)).symmEq room))

end TimeTravelZF.Inaccessible.Induction.Provenance
