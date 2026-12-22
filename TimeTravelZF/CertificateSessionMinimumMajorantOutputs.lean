import TimeTravelZF.CertificateSessionMinimumMajorantFields
import TimeTravelZF.CertificateSessionMinimumMajorantGate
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



open Arithmetic.Certificate
open Arithmetic.Certificate.Majorant
open MinimumFold.AmbientData.FramePack (readSlot)
variable {d : Nat}




variable {Γ : Aux.F → List (Formula n)}
open MinimumRebuildCode (Produces)

theorem nextPaid (gt : 3 < d) (D : Session) (a t : Term n)
    (hc : Below (fun A => Certificate.context (Γ A))) :
    Paid (d := d) (Γ := Γ)
      (X := fun A => .eq (.binary (entry D A).next a t) (next D A a t))
      (fun A => nextEq gt D A a t) := by
  let ts := ProofTree.Path.binaryArgs a t
  have u := Below.generated (Opaque.nextTerm D (.var (n := 2) 0) (.var 1))
  exact ⟨hc,(Below.app (xs := fun _ => ts) u.compiled (fun _ => .constant _)).pair
    (Below.generated (Opaque.nextTerm D a t)),nextBound gt D a t Γ hc⟩

theorem pricedProgram {f : Aux.F → Program n} (h : GateCode.Generates f) : Majorant.Priced f := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨g,hg⟩ := majorize (Inputs.Test.term t)
  refine ⟨g,fun A => ?_⟩
  change Certificate.program (f A) ≤ _
  rw [← ht]
  exact hg _ _ (fun i => Fin.cases (Nat.le_refl _) (fun j => Fin.elim0 j) i)

theorem resumePaid (D : Session) (a t : Term n)
    (hc : Below (fun A => Certificate.context (Γ A)))
    (lt : ∀ A, Slot.formulaPeak (resumeLaw D.k A Term.var) < d) :
    Paid (d := d) (Γ := Γ)
      (X := fun A => .eq (D.minimumWord (entry D A).resume a t)
        (message (originAt t) (D.minimumOutput A a t)))
      (fun A => resumeEq D A a t (lt A)) := by
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g i
  let ts := triple i (Travel.pair v (offer v t)) g
  have u := pricedProgram (Produces.programResume D.k)
  have q := Below.generated (Produces.resume D.k g (branchArgument t) (branchProofs t)
    (branchFormula t) (fst (papers t)) (snd (snd (localData t))) (originAt t))
  exact ⟨hc,(Below.app (xs := fun _ => ts) u (fun _ => .constant _)).pair q,
    resumeBound D a t Γ hc lt⟩

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
