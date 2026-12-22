import TimeTravelZF.CertificateSessionMinimumMajorantCalculus
import TimeTravelZF.CertificateSessionMinimumResume

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Program Stopping PRLogic PRA Parameter
open Pattern (eval)
open Aux.Replay.Numeric
open MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (good readSlot)
variable {m k d : Nat}

theorem fixedAt {Γ : Aux.F → List (Formula m)} {X : Aux.F → Formula k}
    (ts : Fin k → Term m) (p : ∀ A, Proof [] (X A))
    (lt : ∀ A, Slot.formulaPeak (X A) < d)
    (hc : Below (fun A => context (Γ A))) (hp : Below (fun A => arithmetic (p A))) :
    HasBound (d := d) (Γ := Γ) (X := fun A => (X A).subst ts)
      (fun A => Procedure.fixed ts (p A) (lt A)) := by
  let n := Slot.maximum (fun i => term (ts i))
  obtain ⟨f,hf⟩ := (hc.envelope hp).envelope (Below.constant n)
  obtain ⟨g,hg⟩ := canonical (Δ := []) m d parameter
  obtain ⟨u,hu⟩ := majorize Shift.form
  refine ⟨(tree.after (Resources.expanded u)).after (g.after f),fun A z => ?_⟩
  let b := max (formulaCode A) z
  have h : ∀ i, two (formulaCode A) z i ≤ f.run b :=
    fun i => Fin.cases (Nat.le_trans (Nat.le_max_left ..) (f.grow _))
      (Fin.cases (Nat.le_trans (Nat.le_max_right ..) (f.grow _)) (fun j => Fin.elim0 j)) i
  have coeff : max (max (context (Γ A)) (arithmetic (p A))) n ≤ f.run b :=
    Nat.le_trans (hf A) (f.mono (Nat.le_max_left ..))
  obtain ⟨l,r⟩ := Nat.max_le.mp coeff
  exact (hg _ _ h).fixedBound hu (fun _ t => nomatch t) (good m d parameter)
    ((decoder m).env parameter) ts (p A) (lt A)
    (fun i => Nat.le_trans (Slot.below (fun i => term (ts i)) i)
      (Nat.le_trans r (g.grow _))) (Nat.max_le.mp l).1 (Nat.max_le.mp l).2

theorem procCast {S : Slot 2} {Γ : List (Formula m)} {X Y : Formula m}
    (e : X = Y) (p : Procedure S Γ X) (q : Procedure S Γ X = Procedure S Γ Y)
    {Δ : List (Formula 2)} {w : Term 2} {σ : Pattern.Slots 2 m}
    (ok : S.Good Δ) (v : Template.Standard.Admissible Δ σ w) (G : Template.Ambient Δ w) :
    ((q.mp p).run ok v G).code = (p.run ok v G).code := by cases e; rfl

end TimeTravelZF.Arithmetic.Certificate.Majorant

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


open MinimumRebuildCode (Produces)
open Service.Least.Output (layout resume values selectors)

theorem resumeRaw (k : Nat) (i v g u args cs f log shelf origin : Term n) :
    Below (fun A => Arithmetic.Certificate.arithmetic
      (Service.Least.Output.read (Δ := Δ) k A i v g u args cs f log shelf origin)) := by
  let σ := Generate.triple i (Travel.pair v (Service.request u args cs f log shelf origin)) g
  let τ := Service.Least.Output.values g args cs f log shelf origin
  have h : Below (fun A => Arithmetic.Certificate.term (layout k A)) :=
    Below.generated (Produces.resume k _ _ _ _ _ _ _)
  have q := Below.generated (Produces.resume k g args cs f log shelf origin)
  unfold Service.Least.Output.read
  exact Below.readTerm σ selectors τ _ (layout k)
    (fun A => Service.Least.Output.resume k A g args cs f log shelf origin)
    (fun A => Service.Least.Output.inst k A g args cs f log shelf origin) h q

theorem resumeRawBound (k : Nat) :
    Below (fun A => Arithmetic.Certificate.arithmetic (resumeProof k A Term.var)) := by
  let t := Term.var (n := 4) 3
  exact resumeRaw k (.var 0) (.var 1) (.var 2) (.var 1) (branchArgument t) (branchProofs t)
    (branchFormula t) (fst (papers t)) (snd (snd (localData t))) (originAt t)

theorem resumeBound (D : Session) (a t : Term n)
    (Γ : Aux.F → List (Formula n)) (hc : Below (fun A => Certificate.context (Γ A)))
    (lt : ∀ A, Slot.formulaPeak (resumeLaw D.k A Term.var) < d) :
    HasBound (d := d) (Γ := Γ)
      (X := fun A => .eq (D.minimumWord (entry D A).resume a t)
        (message (originAt t) (D.minimumOutput A a t)))
      (fun A => resumeEq D A a t (lt A)) := by
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g i
  let σ : Fin 4 → Term n := Fin.cases i (triple v g t)
  obtain ⟨f,h⟩ := fixedAt (Γ := Γ) (X := fun A => resumeLaw D.k A Term.var) σ
    (fun A => resumeProof D.k A Term.var) lt hc (resumeRawBound D.k)
  refine ⟨f,fun A z => ?_⟩
  unfold resumeEq
  dsimp only
  erw [procCast (resumeSub D.k A σ)]
  exact h A z

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
