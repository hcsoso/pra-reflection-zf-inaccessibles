import TimeTravelZF.CertificateSessionMinimumMajorantOpaque
import TimeTravelZF.CertificateSessionMinimumMajorantGate
import TimeTravelZF.CertificateSessionMinimumRestartWith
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

theorem moveObservedPaid (gt : 3 < d) {q r : Aux.F → Term n} {i : Term n}
    {h : ∀ A, Procedure (readSlot n d parameter) (Γ A) (D.minimumObserved a i (q A))}
    {e : ∀ A, Procedure (readSlot n d parameter) (Γ A) (.eq (q A) (r A))}
    (hp : Paid h) (he : Paid e) :
    Paid (Γ := Γ) (X := fun A => D.minimumObserved a i (r A))
      (fun A => moveObserved (D := D) (a := a) (i := i) gt (h A) (e A)) := by
  let g := packed D.fuel D.k a
  let y := reg D.k D.policy g
  have id (v : Term n) := Paid.refl (x := fun _ => v) gt he.ctx (.constant _)
  have pair (v : Term n) := Paid.binary gt .pairCode (id v) he
  exact Paid.join gt
    (Paid.chainEq gt hp.conjLeft (Paid.mapThree gt (Redirect.tickets D.k)
      (id i) (pair (y i)) (id g)))
    (Paid.chainEq gt hp.conjRight (Paid.mapThree gt (Redirect.updates D.k)
      (id (Travel.pair i (y i))) (pair (y (.unary .succ i))) (id g)))

theorem readOnePaid (gt : 3 < d) (hc : Below (fun A => Certificate.context (Γ A)))
    {P : Aux.F → Term 1} {X : Aux.F → Term n} (bound : Small P)
    (e : ∀ A, (P A).subst (Fin.cases .zero Fin.elim0) = X A)
    (c : ∀ A, ArithmeticRow (Γ A) (.eq (.unary (Inputs.Test.term (P A)) .zero)
        ((P A).subst (Fin.cases .zero Fin.elim0))) =
      ArithmeticRow (Γ A) (.eq (.unary (Inputs.Test.term (P A)) .zero) (X A))) :
    Paid (Γ := Γ) (X := fun A => .eq (.unary (Inputs.Test.term (P A)) .zero) (X A))
      (fun A => .small gt ((c A).mp (.evaluate (by decide : 1 ≠ 3) (Fin.cases .zero Fin.elim0) (P A)))) := by
  let σ : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  apply Paid.small gt
  apply (Below.test σ hc bound).congr
  intro A
  apply Nat.le_of_eq
  erw [rowCast (congrArg (Formula.eq (.unary (Inputs.Test.term (P A)) .zero)) (e A))]
  rw [Raw.evaluateRaw]
  rfl

theorem concreteHitPaid (gt : 3 < d)
    {h : ∀ A, Procedure (readSlot n d parameter) (Γ A) (hit (channels A) (context t) (trees t) (target t))}
    (hp : Paid h) :
    Paid (Γ := Γ) (X := fun A => Service.Least.Search.bodyMatches A
      (branchArgument t) (branchProofs t) (branchFormula t))
      (fun A => concreteHit (t := t) gt A (h A)) := by
  let σ : Fin 1 → Term n := Fin.cases .zero Fin.elim0
  have q (A : Aux.F) : (Minimum.question A).subst σ = Minimum.question A := by
    simp only [Minimum.question,tagTerm,TreeScan.Library.Encode.val,Term.subst_binary,
      Term.subst_zero,History.numberSubst]
  have r (A : Aux.F) : (Minimum.receiver A).subst σ = Minimum.receiver A := by
    simp only [Minimum.receiver,Exit.neg,TreeScan.push,TreeScan.Library.Encode.val,Term.subst_binary,
      Term.subst_zero,History.numberSubst]
  have p (A : Aux.F) : (Minimum.parameters A).subst σ = Minimum.parameters A := by
    simp only [Minimum.parameters,Minimum.rest,Travel.pair,TreeScan.Library.Encode.val,
      Term.subst_binary,Term.subst_zero]
  unfold concreteHit
  refine Paid.join gt (Paid.chainEq gt hp.conjLeft ?_) (Paid.join gt hp.conjRight.conjLeft
    (Paid.join gt hp.conjRight.conjRight.conjLeft
      (Paid.chainEq gt hp.conjRight.conjRight.conjRight (Paid.binary gt .nodeCode ?_
        (Paid.binary gt (Lists.transform Minimum.entryCode) (Paid.refl gt hp.ctx (.constant _)) ?_)))))
  · exact readOnePaid gt hp.ctx (Below.generated MinimumRebuildCode.Produces.question) q _
  · exact readOnePaid gt hp.ctx GateTest.receiver r _
  · exact readOnePaid gt hp.ctx GateTest.parameters p _

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
