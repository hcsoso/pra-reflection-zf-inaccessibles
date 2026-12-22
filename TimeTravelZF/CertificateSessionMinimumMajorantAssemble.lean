import TimeTravelZF.CertificateSessionMinimumMajorantRead
import TimeTravelZF.CertificateSessionMinimumMajorantRestart
import TimeTravelZF.CertificateSessionMinimumPaidSeedCargo
import TimeTravelZF.CertificateSessionMinimumMajorantAdapter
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



namespace Opaque.Restart

open Selector (Certified)
open Legacy (binary)
open Replay.SetReply.Ticket.MobilePair.Left.Register (modeAt)
variable {Γ : Aux.F → List (Formula n)}
set_option pp.maxSteps 220

theorem prior (ok : Ready D n d) (pr : priceWidth D.k ≤ d) (a t : Term n) :
    Certified d (fun _ => []) (fun A =>
      .imp (.eq (.unary (source D A).gate (Frozen.callAddress t)) .one) (hit (source D A) a t)) := by
  let gt := ok.seed.wide
  let u := fun A => Formula.eq (.unary (Minimum.Gate.code A) (Frozen.callAddress t)) .one
  let Γ := fun A => [u A]
  have h := uniformRoom (slot := readSlot n d parameter) ok.sizes
  obtain ⟨p,hp⟩ := Legacy.boundedProof D
  have l := Legacy.paidProof (Γ := fun _ => []) hp t (.constant _) h.link
  have z : Below (fun A => Coding.node 3
      (Coding.node (Certificate.formula (u A)) (Certificate.formula (matchesAt (entry D A) t)))) := l.form
  have hu := z.second.first
  have hc : Below (fun A => Certificate.context (Γ A)) := hu.join (.constant _)
  have row := (Legacy.paidProof hp t hc h.link).impElim
    (Paid.givenAt gt (u := fun _ => .zero) hc hu (.constant 0))
  obtain ⟨_,hr⟩ := Selector.readPaid gt ok.ret.fields (Selector.width D pr) t hc
  exact ⟨_,(Paid.chainEq gt (atTestPaid gt D a t hc) (hr.conjLeft.impElim row)).impIntro⟩

theorem observation (D : Session) (a t : Term n) :
    Below (fun A => Certificate.formula (evidence D a t (source D A).resume)) := by
  let i := Term.unary .succ (clock t)
  let g := packed D.fuel D.k a
  let v := reg D.k D.policy g
  let w := fun A => D.minimumWord (source D A).resume a t
  have hw : Majorant.Small w := Below.app
    (xs := fun _ => triple i (Travel.pair (v i) (offer (v i) t)) g)
    (pricedProgram (MinimumRebuildCode.Produces.programResume D.k)) (fun _ => .constant _)
  have u (f : Program 3) (s x : Term n) :
      Majorant.Small (fun A => Term.ternary f s (Travel.pair x (w A)) g) := by
    have p := (Majorant.Equal.binary .pairCode (.fixed (.refl x)) (.refl hw)).src
    exact Below.app (xs := fun A => triple s (Travel.pair x (w A)) g) (f := fun _ => f)
      (.constant _) (Fin.cases (.constant (Certificate.term s)) (Fin.cases p (Fin.cases (.constant (Certificate.term g)) (fun j => Fin.elim0 j))))
  exact (Below.pair (a := fun _ => instruction D.k D.policy g i) (.constant _)
    (u (Redirect.tickets D.k) i (v i))).both
    (Below.pair (a := fun _ => D.qAt a (.unary .succ i)) (.constant _)
      (u (Redirect.updates D.k) (Travel.pair i (v i)) (v (.unary .succ i))))

theorem body (ok : Ready D n d) (pr : priceWidth D.k ≤ d) (a table t : Term n)
    (rows : ∃ p : RowsProof D.k, Below (fun A => Arithmetic.Certificate.arithmetic (p A))) :
    Certified d (fun _ => []) (fun A =>
      .imp (D.waitingState a table t) (.imp (modeAt 2 t) (.imp (hit (source D A) a t)
        (.imp (evidence D a t (source D A).resume) (advance D a table t (binary (source D A).next)))))) := by
  let gt := ok.seed.wide
  have h := uniformRoom (slot := readSlot n d parameter) ok.sizes
  let w := D.waitingState a table t
  let cargo := D.branchCargo a table t
  let j := fun A => hit (source D A) a t
  let obs := fun A => evidence D a t (source D A).resume
  let Γ := fun A => [obs A,j A,modeAt 2 t,cargo,w]
  have check := (atTestPaid (Γ := fun _ => []) gt D a t (.constant _)).ends.1
  have hj : Below (fun A => Certificate.formula (j A)) := check.pair (b := fun _ => .one) (.constant _)
  have he := observation D a t
  have hc : Below (fun A => Certificate.context (Γ A)) :=
    he.join (hj.join (.constant (Certificate.context [modeAt 2 t,cargo,w])))
  have state := Paid.givenAt gt (X := fun _ => w)
    (u := fun _ => .succ (.succ (.succ (.succ .zero)))) hc (.constant _) (.constant 4)
  have added := Paid.givenAt gt (X := fun _ => cargo)
    (u := fun _ => .succ (.succ (.succ .zero))) hc (.constant _) (.constant 3)
  have yes := Paid.givenAt gt (X := j) (u := fun _ => .succ .zero) hc hj (.constant 1)
  have seen := Paid.givenAt gt (X := obs) (u := fun _ => .zero) hc he (.constant 0)
  obtain ⟨p,hp⟩ := rows
  obtain ⟨_,hr⟩ := Selector.readPaid gt ok.ret.fields (Selector.width D pr) t hc
  have matched := hr.conjRight.impElim (Paid.chainEq gt (Paid.symm gt (atTestPaid gt D a t hc)) yes)
  have items := paidRows hp (D.minimumArgs a table t) hc h.rows
  have next := restartEntryPaid (D := D) (a := a) (table := table) (t := t) ok.seed ok.ret
    h.resume items state matched seen added
  have done := Paid.commandTransport (D := D) (a := a) (table := table) (t := t)
    gt (liftedPaid gt D a t hc) next
  have cost := fixedCargoPaid (D := D) (a := a) (table := table) (t := t) ok.seed
  exact ⟨_,(done.impIntro.impIntro.impIntro.impIntro.impElim cost).impIntro⟩

open MinimumFold
open AmbientData (decoder)
open AmbientData.FramePack (good)
open Stopping (two)
open Pattern (eval)

theorem zeroCost : Paid.Costs (fun _ => .zero) :=
  ⟨.same,fun _ _ => Nat.zero_le _⟩

theorem hasLimit (ok : Ready D n d) (pr : priceWidth D.k ≤ d) (a table t : Term n) (P : Scheme)
    (rows : ∃ p : RowsProof D.k, Below (fun A => Arithmetic.Certificate.arithmetic (p A))) :
    ∃ B : Program 2, ∀ A p, Limit P ok a table t B A p := by
  let g := packed D.fuel D.k a
  let i := Term.unary .succ (clock t)
  let v := reg D.k D.policy g i
  let gt := ok.seed.wide
  have hc : Below (fun _ : Aux.F => Certificate.context ([] : List (Formula n))) := .constant _
  have eq := Paid.chainEq gt (physicalPaid gt ok.ret.fields i v v t g (Γ := fun _ => []) hc)
    (Paid.symm gt (atTestPaid gt D a t (Γ := fun _ => []) hc))
  obtain ⟨_,hp⟩ := prior ok pr a t
  obtain ⟨_,hq⟩ := body ok pr a table t rows
  let X := fun A => witness D a table t (source D A)
  have u : Certified d (fun _ => []) X := ⟨_,Paid.join gt hp (Paid.join gt eq hq)⟩
  obtain ⟨r,hr⟩ := u
  let seq (A : Aux.F) := Scan.seq (.unary (decoder n).width param)
    (((decoder n).scope (Δ := []) param).tail 0) (rendered d D a table t A)
  have s : Paid.Costs seq := by
    obtain ⟨f,hf⟩ := Paid.step d 0 hr.ctx hr.form zeroCost
    refine ⟨f,fun A z => ?_⟩
    have h := hf A z
    change eval _ (Scan.cons (seq A) _) ≤ _ at h
    rw [Pattern.consEval] at h
    exact Nat.le_trans (Nat.le_of_lt Majorant.left) h
  have q : Paid.Costs (Paid.code r) := hr.cost
  obtain ⟨f,hf⟩ := Paid.pairCost zeroCost (Paid.pairCost s q)
  refine ⟨f.binary,fun A z => ?_⟩
  refine ⟨(Template.Row.history
    ((r A).run (good n d param) ((decoder n).env param)
      ((decoder n).scope param)) P.language).context ((decoder n).scopeEq param),?_⟩
  rw [Majorant.Bound.binaryEq]
  exact hf A z

end Opaque.Restart
end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
