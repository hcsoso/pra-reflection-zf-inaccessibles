import TimeTravelZF.CertificateSessionMinimumReady
import TimeTravelZF.CertificateSessionMinimumArm
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open History History.Generate History.Generate.Command
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
set_option maxRecDepth 8000
open Inputs Inputs.Archive Inputs.Archive.Links
open Collect.Shared.Reentry
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open Travel.Agreement Travel.Agreement.ProofTree.Depth.Ledger
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Launch.BankSeed.Numerals.Batch.Supply renaming snapshot → boardView

open Collect.Shared (Output)

open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR
open CommandProof (pages message)

namespace MinimumBody

def channels (A : Aux.F) : Channels :=
  ⟨Inputs.Test.term (Minimum.question (n := 1) A), Inputs.Test.term (Minimum.receiver (n := 1) A),
    Inputs.Test.term (Minimum.parameters (n := 1) A)⟩

def concreteHit (gt : 3 < slot.arity) (A : Aux.F)
    (h : Procedure slot Δ (hit (channels A) (context t) (trees t) (target t))) :
    Procedure slot Δ (Service.Least.Search.bodyMatches A (branchArgument t) (branchProofs t)
      (branchFormula t)) := by
  let σ : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  have read (x : Term 1) := ArithmeticRow.evaluate (Δ := Δ) (by decide : 1 ≠ 3) σ x
  have q := read (Minimum.question A)
  have r := read (Minimum.receiver A)
  have p := read (Minimum.parameters A)
  simp only [Minimum.question,Minimum.receiver,Minimum.parameters,Minimum.rest,Exit.neg,TreeScan.push,
    tagTerm,Travel.pair,TreeScan.Library.Encode.val,Term.subst_binary,Term.subst_zero,History.numberSubst] at q r p
  exact join gt (.chainEq gt h.conjLeft (.small gt q)) (join gt h.conjRight.conjLeft
    (join gt h.conjRight.conjRight.conjLeft (.chainEq gt h.conjRight.conjRight.conjRight
      (.binary gt .nodeCode (.small gt r)
        (.binary gt (Lists.transform Minimum.entryCode) (.small gt (.refl _)) (.small gt p))))))

def next (D : Session) (A : Aux.F) (a t : Term n) :=
  (D.minimumOutput A a t).encode (originAt t)

def entry (D : Session) (A : Aux.F) : Entry :=
  ⟨channels A, Inputs.Test.term (next D A (.var 0) (.var 1)), Service.Least.Output.program D.k A⟩

set_option linter.unusedSimpArgs false in
theorem nextSub (D : Session) (A : Aux.F) (a t : Term n) :
    (next D A (.var 0) (.var 1)).subst (ProofTree.Path.binaryArgs a t) = next D A a t := by
  simp only [next,minimumOutput,Output.encode,originAt,Replay.SetReply.Ticket.MobilePair.Left.Register.pack,Travel.pair,Term.subst_binary,Service.Least.Output.substCertificates]
  (subst_formulas Output.encode Collect.Shared.keyAt branchArgument branchProofs branchFormula
    valueAt returnedTree Minimum.Reply.base Service.Least.replies savedTrees savedXs Minimum.goal)
  all_goals simp only [Service.Least.Output.substRebuild,History.numberSubst,packedSub,Generate.decode,History.header,History.seriesSubst,
    Travel.pair,TreeScan.push,Travel.size,clock,clauses,localData,papers,fst,snd,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

def nextEq (gt : 3 < slot.arity) (D : Session) (A : Aux.F) (a t : Term n) :
    Procedure slot Δ (.eq (.binary (entry D A).next a t) (next D A a t)) := by
  have e := ArithmeticRow.evalTerm (Δ := Δ) (ProofTree.Path.binaryArgs a t) (next D A (.var 0) (.var 1))
  rw [nextSub] at e
  exact .small gt e

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
