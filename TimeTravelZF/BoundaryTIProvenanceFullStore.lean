import TimeTravelZF.BoundaryTIProvenanceCargoStep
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
set_option maxHeartbeats 1600000 in
theorem subCarried (σ : Fin n → Term m) (M : Transfer.Funded.Model) (scanner : Program 3)
    (input : Term n) (k : Nat) (cfg : Header n) (src : Row n) (tab labels tape g shelf : Term n) :
    (carriedAt M scanner input k cfg src tab labels tape g shelf).subst σ =
      carriedAt M scanner (input.subst σ) k (subHeader σ cfg) (subRow σ src)
        (tab.subst σ) (labels.subst σ) (tape.subst σ) (g.subst σ) (shelf.subst σ) := by
  simp only [carriedAt,subHeader,subRow,cargo,filesAt,siteAt]
  subst_formulas TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.physical TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.BankOnly.holds TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Journal.filed filtered fundedPages

def complete (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n) (tab : Term n)
    (s : State n) (labels tape shelf : Term n) :=
  Formula.conj (valid test T k cfg tab s)
    (equipped M scanner input k cfg tab s labels tape shelf)

theorem subComplete (σ : Fin n → Term m) (M : Transfer.Funded.Model) (scanner : Program 3)
    (input : Term n) (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n)
    (tab : Term n) (s : State n) (labels tape shelf : Term n) :
    (complete M scanner input test T k cfg tab s labels tape shelf).subst σ =
      complete M scanner (input.subst σ) test T k (subHeader σ cfg) (tab.subst σ)
        (subState σ s) (labels.subst σ) (tape.subst σ) (shelf.subst σ) := by
  unfold complete
  unfold equipped
  rw [Formula.subst,subValid,Formula.subst,subCarried,Formula.subst,subChecks]
  simp only [subState]
  subst_formulas TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Numerical.numerical

def assignAll (cfg : Header n) (tab t input : Term n) (xs : List (Term n)) (i : Fin 29) :=
  if i.val < 20 then xs.getD i.val .zero
  else (input :: parameters cfg tab t).getD (i.val - 20) .zero

def decodeAll (σ : Fin 29 → Term n) : State n :=
  ⟨⟨σ 0,σ 1,σ 2,σ 3,σ 4,σ 5,σ 6,σ 7,σ 8,σ 9,σ 28⟩,σ 10,σ 11,σ 12,σ 13,σ 14,σ 15,σ 16⟩

def contextAt (σ : Fin 29 → Term n) : Header n :=
  ⟨σ 21,σ 22,σ 23,σ 24,σ 25,σ 26⟩

def scheme (M : Transfer.Funded.Model) (scanner : Program 3) (test : Program 1)
    (T : Signed.Formula) (k : Nat) (σ : Fin 29 → Term n) :=
  complete M scanner (σ 20) test T k (contextAt σ) (σ 27) (decodeAll σ) (σ 17) (σ 18) (σ 19)

theorem subScheme (σ : Fin n → Term m) (M : Transfer.Funded.Model) (scanner : Program 3)
    (test : Program 1) (T : Signed.Formula) (k : Nat) (τ : Fin 29 → Term n) :
    (scheme M scanner test T k τ).subst σ =
      scheme M scanner test T k (fun i => (τ i).subst σ) := by
  unfold scheme
  rw [subComplete]
  rfl

def storedAt (M : Transfer.Funded.Model) (scanner : Program 3) (input : Term n)
    (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n) (tab t z : Term n) :=
  scheme M scanner test T k (assignAll cfg tab t input (vector 20 z))

def saveAll {s : State n} (old : Proof Δ (complete M scanner input test T k cfg tab s labels tape shelf)) :
    Proof Δ (storedAt M scanner input test T k cfg tab s.current.tape
      (Answers.pack (fields s ++ [labels,tape,shelf]))) := by
  let ys := fields s ++ [labels,tape,shelf]
  let σ := assignAll cfg tab s.current.tape input ys
  let τ := assignAll cfg tab s.current.tape input (vector 20 (Answers.pack ys))
  have e (i : Fin 29) : Proof Δ (.eq (σ i) (τ i)) := by
    unfold σ τ assignAll
    split
    · rename_i h
      exact NumericBridge.projection ys h h
    · exact .refl _
  have h : Proof Δ ((scheme M scanner test T k Term.var).subst σ) := by
    rw [subScheme]
    exact old
  have ok := simultaneous _ σ τ e h
  rw [subScheme] at ok
  exact ok

end Full

end TimeTravelZF.Inaccessible.Induction.Provenance
