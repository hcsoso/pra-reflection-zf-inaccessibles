import TimeTravelZF.BoundaryTIProvenanceFrozenPreserve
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open Cert.Vault.Special.Mixed (guarded selectLive selectZero extract)
variable {extra : Program 1}

def addressOf (z : Term n) := fst (snd (snd (snd (fst (snd (snd z))))))

def late (z : Term n) := Internal.lower (key z) (.numeral 11)

def guardedBy (z base : Term n) :=
  Formula.imp (.eq (addressOf z) .zero) (.imp (late z) (mem base z))

def filterCode : Program 2 := Inputs.Test.code (guardedBy (.var 0) (.var 1))

def filteredAt (base g : Term n) := Entries.allAt filterCode g base

def filterEq (z base : Term n) :
    Inputs.Test.Reflects (Fin.cases z (Fin.cases base Fin.elim0)) filterCode (guardedBy z base) := by
  have r := Inputs.Test.correct (Fin.cases z (Fin.cases base Fin.elim0))
    (show QuantifierFree (guardedBy (.var (n := 2) 0) (.var 1)) from
      .imp (.eq _ _) (.imp (.eq _ _) (.eq _ _)))
  simp only [guardedBy,addressOf,late,key,hd,frameOf,fst,snd,Internal.lower,mem,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst,Fin.cases_zero] at r
  exact r

def maskRoot (base : Term n) : Proof Δ (filteredAt base base) := by
  refine Entries.build (.impIntro ?_)
  exact (filterEq _ _).give (.impIntro (.impIntro
    (PRA.under _ (PRA.under _ (Color.slotMem (Inputs.available assumeEq))))))

def maskFresh (old : Proof Δ (filteredAt base g)) (live : Proof Δ (nonzeroTerm (addressOf z))) :
    Proof Δ (filteredAt base (Travel.snoc g z)) :=
  Entries.append old ((filterEq _ _).give
    (.impIntro (.absurd (.impElim (PRA.under _ live) (.logical (.premise .zero))))))

def maskService (old : Proof Δ (filteredAt base g)) (early : Proof Δ (late z).neg) :
    Proof Δ (filteredAt base (Travel.snoc g z)) :=
  Entries.append old ((filterEq _ _).give
    (.impIntro (.impIntro (.absurd (.impElim (PRA.under _ (PRA.under _ early))
      (.logical (.premise .zero)))))))

end Frozen

end TimeTravelZF.Inaccessible.Induction.Provenance
