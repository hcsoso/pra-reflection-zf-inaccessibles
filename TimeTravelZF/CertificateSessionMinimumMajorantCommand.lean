import TimeTravelZF.CertificateSessionMinimumMajorantChange
import TimeTravelZF.CertificateSessionMinimumMajorantOperations

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
variable {n m k : Nat}
set_option maxHeartbeats 4000000
set_option pp.maxSteps 260

open Pattern (eval)
open MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (good readSlot)
variable {d : Nat} {Γ : Aux.F → List (Formula m)} {X Y : Aux.F → Formula m}

open Scan Assembly

namespace Paid


variable {x y : Aux.F → Term m}

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded Dynamic Session
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared (Output)
open TreeScan TreeScan.Travel
variable {D : Session} {a table t : Term m}
set_option maxRecDepth 8192

theorem instantiateSmall (L : Formula (m+1)) (hx : Small x) :
    Below (fun A => formula (L.instantiate (x A))) := by
  let σ : Aux.F → Fin (m+1) → Term m := fun A => Fin.cases (x A) Term.var
  apply Der.formSub L (σ := σ)
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ j => exact .constant _

theorem commandTransport (gt : 3 < d)
    {eq : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) (y A))}
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (CommandProof.advances D a table t (y A))}
    (he : Paid eq) (hp : Paid p) :
    Paid (Γ := Γ) (X := fun A => CommandProof.advances D a table t (x A))
      (fun A => CommandProof.transport gt (eq A) (p A)) := by
  let L := CommandProof.advances D (rise a) (rise table) (rise t) (.var 0)
  have inst (u : Term m) : L.instantiate u = CommandProof.advances D a table t u := by
    simp only [L,CommandProof.advances,Formula.instantiate,Formula.subst,Internal.lower,activeSub,
      clock,fst,Term.subst_unary,Term.subst_binary,dropRise,Term.subst,Fin.cases_zero]
  have u := backAcross (fun A => inst (y A)) hp
    (fun A => congrArg (Procedure _ (Γ A)) (inst (y A)))
  have v := changeAt gt (fun _ => L) (symm gt he) u (.constant _) (instantiateSmall L he.ends.1)
  exact across (fun A => inst (x A)) v (fun A => congrArg (Procedure _ (Γ A)) (inst (x A)))

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
