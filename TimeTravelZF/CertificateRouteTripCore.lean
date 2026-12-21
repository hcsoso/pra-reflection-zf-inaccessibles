import TimeTravelZF.CertificateRouteTripSlots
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



namespace Frozen


open Arithmetic.Certificate.Parameter (Slot Procedure)
open Arithmetic.Certificate.AnswerCode.Route.Service (keyForm needed)

namespace Transit


def requirements (k : Nat) (cfg : Header n) (r : Row n) (tab g u f x c : Term n) :=
  Formula.conj (History.ready k cfg r) (.conj (Internal.lower r.grade .one)
    (returning k cfg.budget tab g r u f x c))

theorem subReturn (σ : Fin n → Term m) :
    (returning k N tab g src u f x c).subst σ =
    returning k (N.subst σ) (tab.subst σ) (g.subst σ) (subRow σ src)
      (u.subst σ) (f.subst σ) (x.subst σ) (c.subst σ) := by
  have h := subMoving σ k N tab src.log src.board g u f x c .zero .zero
  exact congrArg Arithmetic.Certificate.FamilyCode.left h

theorem subRequirements (σ : Fin n → Term m) :
    (requirements k cfg src tab g u f x c).subst σ =
    requirements k (subHeader σ cfg) (subRow σ src) (tab.subst σ) (g.subst σ)
      (u.subst σ) (f.subst σ) (x.subst σ) (c.subst σ) := by
  unfold requirements
  rw [Formula.subst,Formula.subst,subReady,subReturn]
  simp only [Internal.lower,Formula.subst,Term.subst_binary,Term.subst_one,subRow,subHeader]
  <;> rfl

def core (k : Nat) : Formula 23 :=
  let h : Header 23 := ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5⟩
  let r : Row 23 := ⟨.var 6,.var 7,.var 8,.var 9,.var 10,.var 11,.var 12,
    .var 13,.var 14,.var 15,.var 16⟩
  requirements k h r (.var 17) (.var 18) (.var 19) (.var 20) (.var 21) (.var 22)

def embed : Fin 23 → Term 26 := fun i => .var ⟨i.val, by omega⟩

theorem coreEq (k : Nat) : (core k).subst embed = before k := by
  unfold core
  rw [subRequirements]
  rfl

def screenMap : Fin 26 → Term 29 := fun i =>
  .var (match i.val with
    | 0 => 21 | 1 => 22 | 2 => 23 | 3 => 24 | 4 => 25 | 5 => 26
    | 6 => 0 | 7 => 1 | 8 => 2 | 9 => 3 | 10 => 4 | 11 => 5 | 12 => 6
    | 13 => 7 | 14 => 8 | 15 => 9 | 16 => 28 | 17 => 27 | 18 => 10
    | 19 => 11 | 20 => 12 | 21 => 13 | 22 => 14 | _ => 0)

open Arithmetic.Certificate

theorem screenEq (k : Nat) : (before k).subst screenMap =
    Formula.conj (FamilyCode.ready k) (.conj (Internal.lower (.var 9) .one)
      (FamilyCode.left (FamilyCode.left (FamilyCode.moving k)))) := by
  change (requirements k header row (.var 17) (.var 18) (.var 19) (.var 20) (.var 21) tree).subst _ = _
  rw [subRequirements]
  rfl

end Transit
end Frozen
end TimeTravelZF.Inaccessible.Induction.Provenance