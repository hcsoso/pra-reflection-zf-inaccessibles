import TimeTravelZF.CertificateSessionMinimumMajorantCommand
import TimeTravelZF.CertificateSessionMinimumMajorantFields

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

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least renaming two → pairGoals
variable {r : Aux.F → Output m} {origin : Aux.F → Term m}

theorem returnOutput (gt : 3 < d) (lt : Slot.formulaPeak Procedure.fieldSchema < d)
    {eq : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) ((r A).encode (origin A)))}
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (CommandProof.updated D a table (origin A) (r A))}
    (he : Paid eq) (hp : Paid p) :
    Paid (Γ := Γ) (X := fun A => D.active a table (x A))
      (fun A => Dynamic.putReturn gt lt (eq A) (p A)) := by
  have top := first lt he
  have pages := second lt top
  have data := first lt (second lt he)
  have ctx := second lt data
  have more := second lt (second lt he)
  have args₀ := first lt more
  have rest₀ := second lt more
  have dest := second lt rest₀
  let L := Dynamic.schema D.fuel D.site D.k D.init D.send D.reply D.scanner
  let src := fun A => Dynamic.values (r A).time (r A).journal (r A).labels (r A).tape
    (r A).frame (r A).shelf (pairGoals (r A).target (Exit.neg (r A).target))
    (r A).values (r A).proofs (r A).target (origin A) a table
  let dst := fun A => Dynamic.values (clock (x A)) (fst (papers (x A))) (snd (papers (x A)))
    (fst (localData (x A))) (fst (snd (localData (x A)))) (snd (snd (localData (x A))))
    (fst (fst (clauses (x A)))) (snd (fst (clauses (x A)))) (fst (snd (clauses (x A))))
    (fst (snd (snd (clauses (x A))))) (snd (snd (snd (clauses (x A))))) a table
  have before (A : Aux.F) : L.subst (src A) = CommandProof.updated D a table (origin A) (r A) :=
    Dynamic.inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have after (A : Aux.F) : L.subst (dst A) = D.active a table (x A) :=
    Dynamic.inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have initial := backAcross before hp (fun A => congrArg (Procedure _ (Γ A)) (before A))
  unfold Dynamic.putReturn
  refine across after (transport (f := src) (g := dst) gt L ?_ initial) _
  exact consEq (symm gt (first lt top))
    (consEq (symm gt (first lt pages))
    (consEq (symm gt (second lt pages))
    (consEq (symm gt (first lt data))
    (consEq (symm gt (first lt ctx))
    (consEq (symm gt (second lt ctx))
    (consEq (symm gt (first lt args₀))
    (consEq (symm gt (second lt args₀))
    (consEq (symm gt (first lt rest₀))
    (consEq (symm gt (first lt dest))
    (consEq (symm gt (second lt dest))
    (consEq (refl (x := fun _ => a) gt he.ctx (.constant _))
    (consEq (refl (x := fun _ => table) gt he.ctx (.constant _))
    (fun i => Fin.elim0 i)))))))))))))

theorem writeOutput (gt : 3 < d) (lt : Slot.formulaPeak Procedure.fieldSchema < d)
    {eq : ∀ A, Procedure (readSlot m d parameter) (Γ A) (.eq (x A) ((r A).encode (origin A)))}
    {p : ∀ A, Procedure (readSlot m d parameter) (Γ A) (CommandProof.updated D a table (origin A) (r A))}
    {tick : ∀ A, Procedure (readSlot m d parameter) (Γ A) (Internal.lower (r A).time (.unary .succ (clock t)))}
    (he : Paid eq) (hp : Paid p) (ht : Paid tick) :
    Paid (Γ := Γ) (X := fun A => CommandProof.advances D a table t (x A))
      (fun A => CommandProof.writeOutput (r := r A) gt lt (eq A) (p A) (tick A)) :=
  join gt (bound gt (symm gt (first lt (first lt he)))
    (refl (x := fun _ => .unary .succ (clock t)) gt he.ctx (.constant _)) ht)
    (returnOutput gt lt he hp)

end Paid
end TimeTravelZF.Arithmetic.Certificate.Majorant
