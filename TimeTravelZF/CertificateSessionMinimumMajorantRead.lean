import TimeTravelZF.CertificateSessionMinimumMajorantSelector
import TimeTravelZF.CertificateSessionMinimumMajorantChange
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



namespace Selector
variable {Γ : Aux.F → List (Formula n)}

def related (args certs f : Term n) (y : Aux.F → Term n) (A : Aux.F) :=
  Gates.relates (hit (channels A) args certs f) (y A)

theorem hitSize (args certs f : Term n) :
    Below (fun A => Certificate.formula (hit (channels A) args certs f)) := by
  have q := fieldSmall (n := n) (f := fun A => (channels A).question) GateCode.question
  have r := fieldSmall (n := n) (f := fun A => (channels A).receiver) GateCode.receiver
  have p := fieldSmall (n := n) (f := fun A => (channels A).parameters) GateCode.parameters
  let z := selectedKey args certs f
  let w := Annotation.frame (note z)
  let ns := Env.nums w
  have u := (Majorant.Equal.binary .nodeCode (.refl r)
    (.binary (Lists.transform Minimum.entryCode)
      (.fixed (.refl (Grid.indices (Script.Scan.hd ns)))) (.refl p))).src
  unfold hit row
  dsimp only
  apply Below.both
  · exact Below.pair (.constant _) q
  · apply Below.both (.constant _)
    apply Below.both (.constant _)
    exact Below.pair (.constant _) u

theorem relatedSize (args certs f : Term n) {y : Aux.F → Term n} (hy : Majorant.Small y) :
    Below (fun A => Certificate.formula (related args certs f y A)) := by
  have h := hitSize args certs f
  have r := hy.pair (b := fun _ => .one) (.constant _)
  exact (h.arrow r).both (r.arrow h)

theorem resultSize (t : Term n) : Majorant.Small (fun A => result (channels A) t) :=
  Below.app (xs := fun _ => ProofTree.Path.binaryArgs (Travel.pair (context t) (trees t)) (target t))
    (pricedProgram Opaque.selectorGen) (fun _ => .constant _)

def Certified (d : Nat) (Γ : Aux.F → List (Formula n)) (X : Aux.F → Formula n) :=
  ∃ p : ∀ A, Procedure (readSlot n d parameter) (Γ A) (X A), Paid p

theorem change {X Y : Aux.F → Formula n} {x y : Term n}
    (gt : 3 < d) (P : Aux.F → Formula (n+1))
    {e : ∀ A, Procedure (readSlot n d parameter) (Γ A) (.eq x y)} (he : Paid e)
    (hx : ∀ A, (P A).instantiate x = X A) (hy : ∀ A, (P A).instantiate y = Y A)
    (hp : Below (fun A => Certificate.formula (P A)))
    (hq : Below (fun A => Certificate.formula (Y A)))
    (h : Certified d Γ X) : Certified d Γ Y := by
  cases (show (fun A => (P A).instantiate x) = X from funext hx)
  cases (show (fun A => (P A).instantiate y) = Y from funext hy)
  obtain ⟨q,hq'⟩ := h
  exact ⟨_,Paid.changeAt gt P he hq' hp hq⟩

theorem readPaid (gt : 3 < d) (lt : Slot.formulaPeak Procedure.fieldSchema < d)
    (ok : ∀ A, Slot.formulaPeak (law A) < d) (t : Term n)
    (hc : Below (fun A => Certificate.context (Γ A))) :
    Certified d Γ (related (context t) (trees t) (target t) (fun A => result (channels A) t)) := by
  let args := context t
  let certs := trees t
  let f := target t
  let x := Travel.pair args certs
  let y := fun A => result (channels A) t
  let σ := ProofTree.Path.binaryArgs x f
  have hy := resultSize t
  have e := Paid.refl (x := fun _ => x) gt hc (.constant _)
  let P := related (.var 0) (rise (snd x)) (rise f) (fun A => rise (y A))
  let Q := related (rise args) (.var 0) (rise f) (fun A => rise (y A))
  have p (u : Term n) (A : Aux.F) : (P A).instantiate u = related u (snd x) f y A := by
    simp only [P,related,Gates.relates,Formula.instantiate,Formula.subst,hitSub,dropRise,
      Term.subst_one,Term.subst,Fin.cases_zero]
  have q (u : Term n) (A : Aux.F) : (Q A).instantiate u = related args u f y A := by
    simp only [Q,related,Gates.relates,Formula.instantiate,Formula.subst,hitSub,dropRise,
      Term.subst_one,Term.subst,Fin.cases_zero]
  refine change gt Q (e.second lt) (q _) (q _) (relatedSize _ _ _ hy.liftTerm)
    (relatedSize _ _ _ hy) ?_
  refine change gt P (e.first lt) (p _) (p _) (relatedSize _ _ _ hy.liftTerm)
    (relatedSize _ _ _ hy) ?_
  obtain ⟨r,hr⟩ := boundedProof
  have z (A : Aux.F) : (law A).subst σ = related (fst x) (snd x) f y A := by
    simp only [law,related,Gates.relates,MinimumBody.schema,Formula.subst,hitSub,
      fst,snd,Term.subst_unary,Term.subst_one,Term.subst,σ,ProofTree.Path.binaryArgs,Fin.cases_zero]
    rfl
  rw [← show (fun A => (law A).subst σ) = related (fst x) (snd x) f y from funext z]
  exact ⟨_,Paid.fixed (fun _ => σ) r ok hc hr (fun _ => .constant _)⟩

end Selector
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
