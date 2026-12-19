import TimeTravelZF.BoundaryTIProvenanceCode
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

theorem subStoredAt (σ : Fin n → Term m) (test : Program 1) (T : Signed.Formula)
    (k : Nat) (cfg : Header n) (tab t z : Term n) :
    (storedAt test T k cfg tab t z).subst σ =
      storedAt test T k (subHeader σ cfg) (tab.subst σ) (t.subst σ) (z.subst σ) := by
  unfold storedAt
  rw [subValid]
  have e : subState σ (unpackState cfg tab t z) =
      unpackState (subHeader σ cfg) (tab.subst σ) (t.subst σ) (z.subst σ) := by
    have proj (i : Nat) (ys : List (Term n)) :
        (ys.getD i .zero).subst σ = (ys.map (Term.subst σ)).getD i .zero := by
      simp only [List.getD,List.getElem?_map]
      cases ys[i]? <;> simp [Term.subst_zero]
    have atIndex (i : Fin 25) :
        (assign cfg tab t (vector 17 z) i).subst σ =
          assign (subHeader σ cfg) (tab.subst σ) (t.subst σ) (vector 17 (z.subst σ)) i := by
      unfold assign
      split
      · rw [proj,substVector]
      · rw [proj]; rfl
    simp only [subState,unpackState,parse,subRow,atIndex]
  rw [e]

theorem headerRise (σ : Fin n → Term m) (cfg : Header n) :
    subHeader (lift σ) (liftHeader cfg) = liftHeader (subHeader σ cfg) := by
  simp only [liftHeader,subHeader,subRise]

theorem headerDrop (cfg : Header n) (x : Term n) :
    subHeader (Fin.cases x Term.var) (liftHeader cfg) = cfg := by
  simp only [liftHeader,subHeader,dropRise]

def atTape (test : Program 1) (T : Signed.Formula) (k : Nat) (cfg : Header n) (tab t : Term n) :=
  Formula.ex (storedAt test T k (liftHeader cfg) (rise tab) (rise t) (.var 0))

theorem subAtTape (σ : Fin n → Term m) (test : Program 1) (T : Signed.Formula)
    (k : Nat) (cfg : Header n) (tab t : Term n) :
    (atTape test T k cfg tab t).subst σ =
      atTape test T k (subHeader σ cfg) (tab.subst σ) (t.subst σ) := by
  change Formula.ex ((storedAt _ _ _ _ _ _ _).subst (lift σ)) = _
  rw [subStoredAt,headerRise,subRise,subRise]
  rfl

def storeAtTape {s : State n} (h : Proof Δ (valid test T k cfg tab s)) :
    Proof Δ (atTape test T k cfg tab s.current.tape) := by
  refine .exIntro (encodeState s) ?_
  rw [Formula.instantiate,subStoredAt,headerDrop,dropRise,dropRise]
  exact saveState h

end TimeTravelZF.Inaccessible.Induction.Provenance
