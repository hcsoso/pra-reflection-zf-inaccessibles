import TimeTravelZF.CertificateSessionMinimumLiteral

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

def resumeLaw (k : Nat) (A : Aux.F) (σ : Fin 4 → Term n) :=
  let i := σ 0
  let v := σ 1
  let g := σ 2
  let t := σ 3
  Formula.eq (.ternary (Service.Least.Output.program k A) i (Travel.pair v (offer v t)) g)
    (Service.Least.Output.resume k A g (branchArgument t) (branchProofs t) (branchFormula t)
      (fst (papers t)) (snd (snd (localData t))) (originAt t))

def resumeProof (k : Nat) (A : Aux.F) (σ : Fin 4 → Term n) : Proof [] (resumeLaw k A σ) :=
  let t := σ 3
  Service.Least.Output.read k A (σ 0) (σ 1) (σ 2) (σ 1) (branchArgument t) (branchProofs t)
    (branchFormula t) (fst (papers t)) (snd (snd (localData t))) (originAt t)

set_option linter.unusedSimpArgs false in
theorem resumeSub (k : Nat) (A : Aux.F) (σ : Fin 4 → Term n) :
    (resumeLaw k A Term.var).subst σ = resumeLaw k A σ := by
  simp only [resumeLaw,Formula.subst,Term.subst_ternary,Term.subst,Service.Least.Output.resume,
    Service.Least.Output.substRequest,Service.Least.Output.substCertificates]
  (subst_formulas offer originAt branchArgument branchProofs branchFormula Service.Least.formulas
    Minimum.goal returnedTree savedXs savedTrees liveTree note selectedKey)
  all_goals simp only [History.numberSubst,Generate.decode,History.header,History.seriesSubst,
    Travel.pair,TreeScan.push,Travel.size,clock,clauses,localData,papers,fst,snd,Term.subst_unary,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

def resumeEq (D : Session) (A : Aux.F) (a t : Term n)
    (bound : Slot.formulaPeak (resumeLaw D.k A Term.var) < slot.arity) :
    Procedure slot Δ (.eq (D.minimumWord (entry D A).resume a t)
      (message (originAt t) (D.minimumOutput A a t))) := by
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g i
  let σ : Fin 4 → Term n := Fin.cases i (triple v g t)
  have e : Procedure slot Δ ((resumeLaw D.k A Term.var).subst σ) :=
    .fixed σ (resumeProof _ _ _) bound
  rw [resumeSub] at e
  exact e

def restartWitness (room : SeedRoom D.k slot) (ret : Guarded.Return.Room D.k slot) (A : Aux.F)
    (rows : Slot.formulaPeak (MinimumRows.law D.k A Term.var) < slot.arity)
    (resume : Slot.formulaPeak (resumeLaw D.k A Term.var) < slot.arity)
    (state : Procedure slot Δ (D.waitingState a table t))
    (gate : Procedure slot Δ (matchesAt (entry D A) t))
    (obs : Procedure slot Δ (D.minimumObserved a (.unary .succ (clock t))
      (D.minimumWord (entry D A).resume a t))) :
    Procedure slot Δ (.conj (.eq (.binary (entry D A).next a t) (next D A a t))
      (D.observedReady a table (originAt t) (D.minimumOutput A a t))) := by
  have seen := moveObserved (D := D) (a := a) (i := .unary .succ (clock t)) room.wide
    obs (resumeEq D A a t resume)
  exact join room.wide (nextEq room.wide D A a t)
    (minimumReady (D := D) (a := a) (table := table) (t := t) room ret A rows state
      (concreteHit (t := t) room.wide A gate) seen)

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
