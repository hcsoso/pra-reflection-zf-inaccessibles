import TimeTravelZF.CertificateSessionMinimumMajorantTerm
import TimeTravelZF.CertificateSessionMinimumMajorantDecoder
import TimeTravelZF.CertificateSessionMinimumRebuildCodePrograms

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Program Stopping PRLogic PRA Parameter
open Pattern (eval)
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (good readSlot)
variable {m k d : Nat}

def Below (u : Aux.F → Nat) := ∃ f : Bound, ∀ A, u A ≤ f.run (formulaCode A)

namespace Below
variable {x y : Aux.F → Nat}
theorem constant (j : Nat) : Below (fun _ => j) :=
  ⟨.floor j,fun _ => Nat.le_max_left ..⟩

theorem congr (h : Below x) (le : ∀ A, y A ≤ x A) : Below y := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun A => Nat.le_trans (le A) (hf A)⟩

theorem join (l : Below x) (r : Below y) : Below (fun A => Coding.node (x A) (y A)) := by
  obtain ⟨f,hf⟩ := l
  obtain ⟨g,hg⟩ := r
  refine ⟨square.after (f.sup g),fun A => ?_⟩
  exact below (Nat.le_trans (hf A) (Nat.le_max_left ..)) (Nat.le_trans (hg A) (Nat.le_max_right ..))

theorem cons {A : Aux.F → Formula m} {Γ : Aux.F → List (Formula m)}
    (a : Below (fun B => formula (A B))) (c : Below (fun B => context (Γ B))) :
    Below (fun B => context (A B :: Γ B)) := a.join c

theorem generated {x : Aux.F → Term m} (hx : MinimumRebuildCode.Produces x) :
    Below (fun A => term (x A)) := by
  obtain ⟨t,ht⟩ := hx
  obtain ⟨f,hf⟩ := majorize (Test.term t)
  refine ⟨f,fun A => ?_⟩
  change term (x A) ≤ _
  rw [← ht]
  exact hf _ _ (fun i => Fin.cases (Nat.le_refl _) (fun j => Fin.elim0 j) i)

theorem test {Γ : Aux.F → List (Formula m)} {x : Aux.F → Term k}
    (σ : Fin k → Term m) (hc : Below (fun A => context (Γ A))) (hx : Below (fun A => term (x A))) :
    Below (fun A => arithmetic (Test.termEq (Δ := Γ A) σ (x A))) := by
  obtain ⟨f,hf⟩ := hc
  obtain ⟨g,hg⟩ := hx
  obtain ⟨c,hc⟩ := majorize CompileTerm.compiler
  let t := Slot.maximum (fun i => term (σ i))
  let z := max 18 (max (m+1) (max k t))
  let u := (Bound.floor z).sup (f.sup g)
  refine ⟨((Raw.step c).repeatAt .same .same).after u,fun A => ?_⟩
  let b := u.run (formulaCode A)
  have hz : z ≤ b := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have hΓ : context (Γ A) ≤ b :=
    Nat.le_trans (hf A) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  have ht : term (x A) ≤ b :=
    Nat.le_trans (hg A) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have e : Raw.Entry b (Γ A) σ := by
    unfold z at hz
    refine ⟨by omega,by omega,by omega,hΓ,fun i => ?_⟩
    exact Nat.le_trans (Slot.below (fun i => term (σ i)) i) (show t ≤ b by omega)
  exact e.bounded hc _ ht

end Below

def parameter := Term.var (n := 2) 1

def HasBound {Γ : Aux.F → List (Formula m)} {X : Aux.F → Formula m}
    (h : ∀ A, Procedure (readSlot m d parameter) (Γ A) (X A)) :=
  ∃ f : Bound, ∀ (A : Aux.F) (p : Nat), eval (two (formulaCode A) p)
    ((h A).run (good m d parameter) ((decoder m).env parameter)
      ((decoder m).scope (Δ := []) parameter)).code ≤ f.run (max (formulaCode A) p)

theorem smallAt {Γ : Aux.F → List (Formula m)} {X : Aux.F → Formula m}
    (gt : 3 < d) (p : ∀ A, ArithmeticRow (Γ A) (X A))
    (hp : Below (fun A => arithmetic (p A).raw)) :
    HasBound (d := d) (Γ := Γ) (X := X) (fun A => .small gt (p A)) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := canonical (Δ := []) m d parameter
  refine ⟨tree.after (g.after f),fun A z => ?_⟩
  have h : ∀ i, two (formulaCode A) z i ≤ f.run (max (formulaCode A) z) :=
    fun i => Fin.cases (Nat.le_trans (Nat.le_max_left ..) (f.grow _))
      (Fin.cases (Nat.le_trans (Nat.le_max_right ..) (f.grow _)) (fun j => Fin.elim0 j)) i
  exact (hg _ _ h).smallBound (fun _ b => nomatch b) (good m d parameter)
    ((decoder m).env parameter) gt (p A)
    (Nat.le_trans (hf A) (f.mono (Nat.le_max_left ..)))

theorem rowCast {Δ : List (Formula m)} {X Y : Formula m} (e : X = Y)
    (p : ArithmeticRow Δ X) (q : ArithmeticRow Δ X = ArithmeticRow Δ Y) :
    arithmetic (q.mp p).raw = arithmetic p.raw := by cases e; rfl

end TimeTravelZF.Arithmetic.Certificate.Majorant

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

theorem nextBound (gt : 3 < d) (D : Session) (a t : Term n)
    (Γ : Aux.F → List (Formula n)) (hc : Below (fun A => Certificate.context (Γ A))) :
    HasBound (d := d) (Γ := Γ)
      (X := fun A => .eq (.binary (entry D A).next a t) (next D A a t))
      (fun A => nextEq gt D A a t) := by
  let x (A : Aux.F) := next D A (.var (n := 2) 0) (.var 1)
  let ts := ProofTree.Path.binaryArgs a t
  let v (A : Aux.F) := ArithmeticRow.evalTerm (Δ := Γ A) ts (x A)
  let eq (A : Aux.F) := congrArg (fun u => Formula.eq (.app (Test.term (x A)) ts) u) (nextSub D A a t)
  let r (A : Aux.F) := (congrArg (ArithmeticRow (Γ A)) (eq A)).mp (v A)
  refine smallAt (d := d) gt r ?_
  have h := Below.test ts hc (Below.generated (Opaque.nextTerm D (.var (n := 2) 0) (.var 1)))
  apply h.congr
  intro A
  unfold r
  rw [rowCast (eq A)]
  unfold v
  rw [Raw.evalRaw]
  exact Nat.le_refl _

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
