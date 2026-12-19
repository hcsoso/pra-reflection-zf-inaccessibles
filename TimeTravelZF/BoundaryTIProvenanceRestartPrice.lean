import TimeTravelZF.BoundaryTIProvenanceRestartPacked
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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (fundedPages)
variable {M : Transfer.Funded.Model} {scanner : Program 3} {input labels tape shelf : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (physical)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.BankTrace
open History History.Generate
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.initial)
variable {dst : Row n} {tags : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.baseCode Labels.tape Labels.startTape)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals (Batch.Mixed.reg Batch.Mixed.tick Batch.Mixed.now Batch.Mixed.beginSafe)
variable {pol : Program 3}

open Command.Launch Command.Launch.BankSeed Command.Launch.BankSeed.Numerals
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.seeded)

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks, advanceSafe → advanceBoot, read → readBoot
variable {idx : Term n}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller renaming strategy → strategyAt
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels renaming stepCode → labelStep

variable {init : Program 1} {emit decide : Program 3} {extra : Term n}

open Transfer.Funded.Packed (readFuel readTree)
open Target (savedPage)

namespace Restart
def cover (k : Nat) (c : Term n) := fst (Launch.root k c .zero)

set_option maxHeartbeats 1600000 in
def coverEq (k : Nat) (c : Term n) :
    Proof Δ (.eq (.unary (Inputs.Test.term (cover k (.var 0))) c) (cover k c)) := by
  have e := Inputs.Test.termEq (Δ := Δ) (Fin.cases c Fin.elim0) (cover k (.var 0))
  have instantiated : (cover k (.var 0)).subst (Fin.cases c Fin.elim0) = cover k c := by
    simp only [cover,Launch.root,packInput,limit,Launch.amount,BankSeed.log,BankSeed.board,BankSeed.before,BankSeed.priorPages,
      BankSeed.tape,BankSeed.births,Permanent.insert,insertLabel,level,pages,Permanent.second,Permanent.first,opening,
      Permanent.table,afterBirth,enlarged,Permanent.glue,Permanent.arrows,roofLabel,
      savedPage,chargedBody,Target.body,Target.pair,parts,companions,addMove,
      Action.tag,Source.cell,Permanent.roof,batch,Travel.pair,fst,snd,Term.subst_binary,Term.subst_unary,
      Term.subst_ternary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst,Fin.cases_zero]
  rw [instantiated] at e
  exact e

def headerEq (M : Transfer.Funded.Model) (k : Nat) (p data : Term n) :
    Proof Δ (.eq (fst (M.input k p)) (fst (Transfer.Funded.Packed.input M k (pair p data)))) := by
  have fuel := readFuel (Δ := Δ) M k p data
  have price := (coverEq (Δ := Δ) k _).symmEq.eqTrans
    ((mapOne _ fuel.symmEq).eqTrans (coverEq k _))
  exact (sameInput k _ p .zero).eqTrans (price.eqTrans (sameInput k _ .zero _))

end Restart

end TimeTravelZF.Inaccessible.Induction.Provenance
