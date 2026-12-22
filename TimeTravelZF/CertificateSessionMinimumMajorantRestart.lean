import TimeTravelZF.CertificateSessionMinimumMajorantObserve
import TimeTravelZF.CertificateSessionMinimumMajorantWrite
import TimeTravelZF.CertificateSessionMinimumPaidSeedReady
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData modeAt)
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




open Arithmetic.Certificate Arithmetic.Certificate.Majorant
open MinimumFold.AmbientData.FramePack (readSlot)
variable {d : Nat} {Γ : Aux.F → List (Formula n)}

theorem constantPaid (gt : 3 < d) {X Y : Aux.F → Formula n}
    {p : ∀ A, Procedure (readSlot n d parameter) (Γ A) (Y A)}
    (hx : Below (fun A => Certificate.formula (X A))) (hp : Paid p) :
    Paid (Γ := Γ) (X := fun A => .imp (X A) (Y A)) (fun A => Service.constant gt (p A)) := by
  unfold Service.constant
  refine Paid.impElim ?_ hp
  apply Paid.small gt
  have u := hp.form.cons hp.ctx
  exact Below.annotate hp.ctx (hp.form.arrow (hx.arrow hp.form)) 1
    (Below.annotate u (hx.arrow hp.form) 1 (Below.annotate (hx.cons u) hp.form 0 (.constant 1)))

theorem clockPaid (gt : 3 < d) (x : Term n) (hc : Below (fun A => Certificate.context (Γ A))) :
    Paid (d := d) (Γ := Γ) (X := fun _ => Internal.lower x x)
      (fun _ => Service.reflexive gt x) := by
  let V := Internal.lower (.var (n := 1) 0) (.var 0)
  let f : Fin 1 → Term n := Fin.cases x Fin.elim0
  have lt : Slot.formulaPeak V < 4 := by decide
  have base := Paid.fixedLaw (Γ := Γ) (Z := V) (fun _ => f) (withinSelf _)
    (Nat.lt_of_lt_of_le lt gt) hc (fun _ => Below.constant _)
  have eq : V.subst f = Internal.lower x x := by
    simp only [V,Internal.lower,Formula.subst,Term.subst_binary,Term.subst]
    rfl
  unfold Service.reflexive
  exact Paid.across (fun _ => eq) base _

theorem restartWitnessPaid (room : SeedRoom D.k (readSlot n d parameter))
    (ret : Guarded.Return.Room D.k (readSlot n d parameter))
    (resume : ∀ A, Slot.formulaPeak (resumeLaw D.k A Term.var) < d)
    {itemsLaw : ∀ A, Procedure (readSlot n d parameter) (Γ A) (MinimumRows.law D.k A (D.minimumArgs a table t))}
    {state : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.waitingState a table t)}
    {hit : ∀ A, Procedure (readSlot n d parameter) (Γ A) (matchesAt (entry D A) t)}
    {obs : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.minimumObserved a (.unary .succ (clock t))
      (D.minimumWord (entry D A).resume a t))}
    {cargo : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.branchCargo a table t)}
    (hitemsLaw : Paid itemsLaw) (hstate : Paid state) (hhit : Paid hit) (hobs : Paid obs) (hcargo : Paid cargo) :
    Paid (Γ := Γ) (X := fun A => .conj (.eq (.binary (entry D A).next a t) (next D A a t))
      (D.observedReady a table (originAt t) (D.minimumOutput A a t)))
      (fun A => restartWitnessWith (D := D) (a := a) (table := table) (t := t)
        room ret A (itemsLaw A) (resume A) (state A) (hit A) (obs A) (cargo A)) := by
  have seen := moveObservedPaid (D := D) (a := a) (i := .unary .succ (clock t)) room.wide
    hobs (resumePaid D a t hstate.ctx resume)
  exact Paid.join room.wide (nextPaid room.wide D a t hstate.ctx)
    (minimumReadyPaid (D := D) (a := a) (table := table) (t := t)
      room ret hstate (concreteHitPaid (t := t) room.wide hhit) seen hcargo hitemsLaw)

theorem restartEntryPaid (room : SeedRoom D.k (readSlot n d parameter))
    (ret : Guarded.Return.Room D.k (readSlot n d parameter))
    (resume : ∀ A, Slot.formulaPeak (resumeLaw D.k A Term.var) < d)
    {itemsLaw : ∀ A, Procedure (readSlot n d parameter) (Γ A) (MinimumRows.law D.k A (D.minimumArgs a table t))}
    {state : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.waitingState a table t)}
    {hit : ∀ A, Procedure (readSlot n d parameter) (Γ A) (matchesAt (entry D A) t)}
    {obs : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.minimumObserved a (.unary .succ (clock t))
      (D.minimumWord (entry D A).resume a t))}
    {cargo : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.branchCargo a table t)}
    (hitemsLaw : Paid itemsLaw) (hstate : Paid state) (hhit : Paid hit) (hobs : Paid obs) (hcargo : Paid cargo) :
    Paid (Γ := Γ) (X := fun A => CommandProof.advances D a table t (.binary (entry D A).next a t))
      (fun A => restartEntryWith (D := D) (a := a) (table := table) (t := t)
        room ret A (itemsLaw A) (resume A) (state A) (hit A) (obs A) (cargo A)) := by
  let gt := room.wide
  have witness := restartWitnessPaid (D := D) (a := a) (table := table) (t := t)
    room ret resume hitemsLaw hstate hhit hobs hcargo
  have h := witness.conjRight
  have data := h.conjRight
  have grade := data.conjRight
  have pair := grade.conjRight
  have pos := pair.conjRight
  have word := (resumePaid D a t hstate.ctx resume).ends.2
  have premise := (Below.pair (a := fun _ => D.qAt a (.unary .succ (clock t)))
    (Below.constant _) word).arrow (Y := fun _ => Formula.falsum) (Below.constant _)
  have ready := Paid.join gt h.conjLeft (Paid.join gt data.conjLeft (Paid.join gt grade.conjLeft
    (Paid.join gt pair.conjLeft (Paid.join gt pos.conjLeft (constantPaid gt premise pos.conjRight)))))
  exact Paid.writeOutput (D := D) (a := a) (table := table) (t := t)
    (r := fun A => D.minimumOutput A a t) (origin := fun _ => originAt t)
    gt ret.fields witness.conjLeft ready (clockPaid gt (.unary .succ (clock t)) hstate.ctx)

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
