import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumCase
import TimeTravelZF.CertificateSessionMinimumMajorantRowsUnderBase
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace AgreementCost

open TreeScan.Library TreeScan.Library.Partial
open Source.Quote (form num lit mk)
open Library.Encode (val)
open Arithmetic.Certificate.Majorant (left right)
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term


theorem shiftedIndex (d i : Nat) :
    shiftAt d i = Signed.Term.var (if i < d then i else i+1) := by
  induction d generalizing i with
  | zero => simp only [shiftAt,Aux.nextVar,Nat.not_lt_zero,ite_false]
  | succ d ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change Aux.subTerm Aux.nextVar (shiftAt d i) = _
      rw [ih]
      simp only [Aux.subTerm,Aux.nextVar,Nat.succ_lt_succ_iff]
      split <;> rfl

def slotRead (w x i : Term n) : Proof []
    (.eq (Env.get (Env.nums (Env.extended true w x)) (.unary .succ i)) (Env.get (Env.nums w) i)) :=
  (Env.readMap (Proof.conjRight (Env.extendEq true w x)) (.unary .succ i)).eqTrans (Env.next _ _ _)

theorem slotReadBound {w x i : Aux.F → Term n} (hw : Small w) (hx : Small x) (hi : Small i) :
    Equal (fun A => Env.get (Env.nums (Env.extended true (w A) (x A))) (.unary .succ (i A)))
      (fun A => Env.get (Env.nums (w A)) (i A)) := by
  let σ (A : Aux.F) : Fin 3 → Term n := Fin.cases (w A) (Fin.cases (x A) (Fin.cases (i A) Fin.elim0))
  have h : ∀ l, Small (fun A => σ A l) := Fin.cases hw (Fin.cases hx (Fin.cases hi (fun j => Fin.elim0 j)))
  have p := Der.fixed (σ := σ) (slotRead (.var 0) (.var 1) (.var 2)) h
  simp only [Env.get,Env.nums,Env.extended,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst] at p
  exact eqOfDer p

theorem shiftSlot {d i : Aux.F → Nat} {x w : Aux.F → Term n}
    (_hd : Small (fun A => Term.numeral (n := n) (d A))) (hx : Small x) (hw : Small w) (hi : Below i) :
    Equal (fun A => Partial.encode (Partial.read (atDepth (d A) (Env.nums (Env.extended true (w A) (x A))))
        (shiftAt (d A) (i A)))) (fun A => Partial.encode (atDepth (d A) (Env.nums (w A)) (i A))) := by
  apply eqOfDer
  apply branches (fun A => i A < d A)
  · intro r hr low
    simp only [shiftedIndex,low,ite_true,Partial.read,atDepth,Partial.encode]
    exact (Equal.refl (n := n) (bin .nodeCode (x := fun _ => .numeral 1) (.constant _)
      (numeralSmall (pull hi hr)))).cert
  · intro r hr high
    have past (A : Aux.F) : ¬ i (r A) + 1 < d (r A) := by have := high A; omega
    have dif (A : Aux.F) : i (r A) + 1 - d (r A) = (i (r A) - d (r A)) + 1 := by have := high A; omega
    simp only [shiftedIndex,high,ite_false,Partial.read,atDepth,past,Partial.encode,dif]
    have h : Below (fun A => i (r A) - d (r A)) := (pull hi hr).congr (fun _ => Nat.sub_le ..)
    have q := slotReadBound (w := fun A => w (r A)) (x := fun A => x (r A))
      (pull hw hr) (pull hx hr) (numeralSmall h)
    exact (Equal.binary .nodeCode (.fixed (.refl (.numeral 0))) q).cert

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
