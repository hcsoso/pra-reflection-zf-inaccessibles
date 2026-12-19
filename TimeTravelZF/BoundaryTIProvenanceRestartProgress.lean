import TimeTravelZF.BoundaryTIProvenanceRestartSteps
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

namespace Restart
def longer (old : Proof Δ (History.extendsBy x t idx)) (step : Proof Δ (Launch.appended k t y)) :
    Proof Δ (History.extendsBy x y (.unary .succ idx)) := by
  have eq := step.symmEq.eqTrans (snocEq _ _)
  exact .conjIntro
    ((mapTwo Lists.drop (.refl _) eq).eqTrans ((dropCons _ _ _).eqTrans (.conjLeft old)))
    ((mapOne Lists.size eq).eqTrans ((sizeCons _ _).eqTrans
      ((mapOne .succ (.conjRight old)).eqTrans (addSucc _ _).symmEq)))

def alignedRun (k : Nat) (pol : Program 3) (_N g i : Term n) :=
  Formula.conj (Batch.safe k (History.header g) (now k pol g i))
    (History.extendsBy (now k pol g .zero).tape (now k pol g i).tape i)

def claimAt (k : Nat) (pol : Program 3) (N g i : Term n) :=
  Formula.imp (alignedRun k pol N g .zero)
    (.imp (Inputs.passes (checks k pol) i g) (alignedRun k pol N g i))

def step (ih : Proof Δ (claimAt k pol N g idx)) :
    Proof Δ (claimAt k pol N g (.unary .succ idx)) := by
  let A := alignedRun k pol N g .zero
  let B := Inputs.passes (checks k pol) (.unary .succ idx) g
  have tests : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih))
    (.logical (.premise (.succ .zero)))) (Inputs.previous tests)
  have advance := advanceBoot (policy := pol) (Proof.conjLeft old) (readBoot (Inputs.lastTest tests))
  exact .impIntro (.impIntro (.conjIntro (.conjLeft advance)
    (longer (.conjRight old) (.conjRight advance))))

theorem alignedFree (k : Nat) (pol : Program 3) (N g idx : Term n) :
    QuantifierFree (alignedRun k pol N g idx) :=
  .conj (.conj (.conj (.eq _ _) (Batch.free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))) (.conj (.eq _ _) (.eq _ _))

theorem subClaim (σ : Fin n → Term m) (k : Nat) (pol : Program 3) (N g idx : Term n) :
    (claimAt k pol N g idx).subst σ =
      claimAt k pol (N.subst σ) (g.subst σ) (idx.subst σ) := by
  simp only [claimAt,alignedRun,Batch.safe,Formula.subst,subReady,subHeader,subRow,
    History.header,Generate.decode,now,reg,History.extendsBy,Prefix.Check.stateSubst]
  subst_formulas History.dots0 History.graph0 History.marks0 History.fuel0 History.pin0
    chargedBody fst snd Inputs.passes plus

def inductionProof (k : Nat) (pol : Program 3) (N g idx : Term n) :
    Proof Δ (claimAt k pol N g idx) := by
  let A := claimAt k pol (rise N) (rise g) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (alignedFree _ _ _ _ _) (.imp (.eq _ _) (alignedFree _ _ _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,subClaim,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.logical (.premise (.succ .zero))))
    · simp only [A,atSuccessor,subClaim,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,subClaim,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim idx all

def reached (steps : Proof Δ (Inputs.passes (checks k pol) idx (Launch.root k c a))) :
    Proof Δ (alignedRun k pol (Launch.limit c) (Launch.root k c a) idx) := by
  have seed := start (Δ := Δ) k pol c a
  have bank := Proof.conjRight (Proof.conjRight (Proof.conjRight seed))
  have span := Proof.conjRight (Proof.conjRight bank)
  have anchor := Proof.conjRight span
  exact .impElim (.impElim (inductionProof _ _ _ _ _)
    (.conjIntro (.conjIntro (.conjLeft seed) (.conjLeft anchor))
      (.conjIntro (dropZero _) (addZero _).symmEq))) steps

end Restart

end TimeTravelZF.Inaccessible.Induction.Provenance
