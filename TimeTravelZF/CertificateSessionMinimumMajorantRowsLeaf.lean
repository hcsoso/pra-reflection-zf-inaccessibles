import TimeTravelZF.CertificateSessionMinimumMajorantRowsBind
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

namespace LiftRows
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Replay.SetReply.Ticket.MobilePair
open Vault.Lower Path.Retain
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term



def leaf (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (j : Nat)
    (w : Frame n) (src dst sl dl : Term n) :=
  Formula.imp (.eq src (tagTerm j sl)) (.imp (.eq dst (tagTerm j dl))
    (.imp (.eq (if j = 1 then src else dst) dst)
      (claim G k ρ w src dst (build w dst .zero .zero))))

def leafProof (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (j : Nat) (hj : j < 9)
    (w : Frame n) (src dst sl dl : Term n) : Proof [] (leaf G k ρ j w src dst sl dl) := by
  let H := [Formula.eq (if j = 1 then src else dst) dst,Formula.eq dst (tagTerm j dl),.eq src (tagTerm j sl)]
  refine .impIntro (.impIntro (.impIntro (.conjIntro (.impIntro ?_)
    (.impIntro (.impIntro (.impIntro ?_))))))
  · let Δ := Check.Cells.tree G w.s w.y src w.x w.c :: H
    have e : Proof Δ (.eq src (tagTerm j sl)) := .logical (.premise (.succ (.succ (.succ .zero))))
    have d : Proof Δ (.eq dst (tagTerm j dl)) := .logical (.premise (.succ (.succ .zero)))
    have old : Proof Δ (Check.Cells.tree G w.s w.y src w.x w.c) := .logical (.premise .zero)
    have s := (mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _)
    have t := (mapOne .leftCode (mapOne .pred d)).eqTrans (headEq _ _)
    exact Parametric.make (.conjIntro (G.change (s.eqTrans t.symmEq) (Parametric.active old))
      (.conjIntro (inactiveAt d (by omega))
        (.conjIntro (inactiveAt d (by omega)) (inactiveAt d (by omega)))))
  · let Δ := MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c ::
      Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c :: Formula.eq (Env.obj w.y) (Env.obj w.v) :: H
    have d : Proof Δ (.eq dst (tagTerm j dl)) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
    have old : Proof Δ (Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c) := .logical (.premise (.succ .zero))
    have ok : Proof Δ (MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c) := .logical (.premise .zero)
    have env : Proof Δ (.eq (Env.obj w.y) (Env.obj w.v)) := .logical (.premise (.succ (.succ .zero)))
    refine MobilePair.Tree.make _ _ (.conjIntro ?_ (.conjIntro (inactiveAt d (by omega))
      (.conjIntro (inactiveAt d (by omega)) (inactiveAt d (by omega)))))
    by_cases h : j = 1
    · have same : Proof Δ (.eq (if j = 1 then src else dst) dst) :=
        .logical (.premise (.succ (.succ (.succ .zero))))
      rw [ite_eq_left h] at same
      have move := Parametric.relabel (.refl _) same (.refl _) old
      exact sameEntry env (Proof.conjLeft (MobilePair.Tree.read move ok))
    · exact inactiveAt d h

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
theorem leafBound (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (j : Nat) (hj : j < 9)
    {w : Aux.F → Frame n} {src dst sl dl : Aux.F → Term n}
    (hw : Frame.Small w) (hsrc : Small src) (hdst : Small dst) (hsl : Small sl) (hdl : Small dl) :
    Der (fun A => leaf G k ρ j (w A) (src A) (dst A) (sl A) (dl A)) := by
  let σ (A : Aux.F) : Fin 15 → Term n :=
    Fin.cases (w A).y (
    Fin.cases (w A).v (
    Fin.cases (w A).x (
    Fin.cases (w A).c (
    Fin.cases (w A).N (
    Fin.cases (w A).p (
    Fin.cases (w A).s (
    Fin.cases (w A).log (
    Fin.cases (w A).labels (
    Fin.cases (w A).tape (
    Fin.cases (w A).bound (
    Fin.cases (src A) (
    Fin.cases (dst A) (
    Fin.cases (sl A) (
    Fin.cases (dl A) (Fin.elim0)))))))))))))))
  have h : ∀ i, Small (fun A => σ A i) :=
    Fin.cases hw.y (
    Fin.cases hw.v (
    Fin.cases hw.x (
    Fin.cases hw.c (
    Fin.cases hw.N (
    Fin.cases hw.p (
    Fin.cases hw.s (
    Fin.cases hw.log (
    Fin.cases hw.labels (
    Fin.cases hw.tape (
    Fin.cases hw.bound (
    Fin.cases hsrc (
    Fin.cases hdst (
    Fin.cases hsl (
    Fin.cases hdl (fun i => Fin.elim0 i)))))))))))))))
  have p := Der.fixed (σ := σ) (leafProof G k ρ j hj ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10⟩
    (.var 11) (.var 12) (.var 13) (.var 14)) h
  simp only [leaf,Formula.subst,claimSub,buildSub,leftSub,rightSub,bindSub,
    joinCode,tagTerm,Travel.pair,TreeScan.push,History.numberSubst,apply_ite,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  simp only [Frame.sub,Term.subst] at p
  exact p

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
