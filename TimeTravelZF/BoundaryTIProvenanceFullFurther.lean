import TimeTravelZF.BoundaryTIProvenanceFullBind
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

namespace Full
def extension (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n)
    (tab prev t : Term n) :=
  Formula.conj (.eq (.binary Inaccessible.proper prev t) .one)
    (.conj (.eq (.binary (game k).legal cfg.budget t) .one)
      (atTape M scanner input test T k cfg tab t))

def further (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n)
    (tab prev : Term n) :=
  Formula.ex (extension M scanner (rise input) test T k (liftHeader cfg) (rise tab) (rise prev) (.var 0))

theorem subExtension (σ : Fin n → Term m) (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula)
    (k : Nat) (cfg : Header n) (tab prev t : Term n) :
    (extension M scanner input test T k cfg tab prev t).subst σ =
      extension M scanner (input.subst σ) test T k (subHeader σ cfg) (tab.subst σ) (prev.subst σ) (t.subst σ) := by
  simp only [extension,Formula.subst,Term.subst_binary,Term.subst_one,subAtTape,subHeader]

theorem subFurther (σ : Fin n → Term m) (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula)
    (k : Nat) (cfg : Header n) (tab prev : Term n) :
    (further M scanner input test T k cfg tab prev).subst σ =
      further M scanner (input.subst σ) test T k (subHeader σ cfg) (tab.subst σ) (prev.subst σ) := by
  change Formula.ex ((extension _ _ _ _ _ _ _ _ _ _).subst (lift σ)) = _
  rw [subExtension,headerRise,subRise,subRise,subRise]
  rfl

theorem liftFurther (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula)
    (k : Nat) (cfg : Header n) (tab prev : Term n) :
    (further M scanner input test T k cfg tab prev).weaken =
      further M scanner (rise input) test T k (liftHeader cfg) (rise tab) (rise prev) := by
  rw [Formula.weaken,← Formula.subst_var ((further _ _ _ _ _ _ _ _ _).rename _),
    Formula.subst_rename,subFurther]
  have e (x : Term n) : x.subst (Term.var ∘ Fin.succ) = rise x := by
    rw [← Term.subst_rename,Term.subst_var]; rfl
  simp only [subHeader,liftHeader,e]


def advanceTape {prev : Term n} {s : State n}
    (h : Proof Δ (.conj (later test T k cfg tab prev s)
      (carriedAt M scanner input k cfg s.current tab labels tape s.log shelf))) :
    Proof Δ (further M scanner input test T k cfg tab prev) := by
  refine .exIntro s.current.tape ?_
  rw [Formula.instantiate,subExtension,headerDrop,dropRise,dropRise,dropRise]
  have step := Proof.conjLeft h
  exact .conjIntro (.conjRight (.conjRight step)) (.conjIntro (.conjLeft (.conjRight step))
    (storeAtTape (s := s) (labels := labels) (tape := tape) (shelf := shelf)
      (.conjIntro (.conjLeft step) (.conjRight h))))

def again (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n) (tab prev : Term n) :
    Retain Δ M scanner input test T k cfg tab prev (further M scanner input test T k cfg tab prev) := by
  intro s tags cells stack
  rw [liftFurther,liftFurther,liftFurther]
  exact advanceTape (s := s) (labels := tags) (tape := cells) (shelf := stack)
    (.logical (.premise .zero))

end Full

end TimeTravelZF.Inaccessible.Induction.Provenance
