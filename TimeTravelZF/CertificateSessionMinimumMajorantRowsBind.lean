import TimeTravelZF.CertificateSessionMinimumMajorantRowsFork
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



def obj (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n)
    (src dst sl dl a : Term n) :=
  Formula.imp (.eq src (tagTerm 10 sl)) (.imp (.eq dst (tagTerm 10 dl))
    (.imp (claim G k ρ (w.bind false) sl dl a)
      (claim G k ρ w src dst (build w dst a .zero))))

def objProof (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n)
    (src dst sl dl a : Term n) : Proof [] (obj G k ρ w src dst sl dl a) := by
  let H := [claim G k ρ (w.bind false) sl dl a,
    Formula.eq dst (tagTerm 10 dl),.eq src (tagTerm 10 sl)]
  refine .impIntro (.impIntro (.impIntro (.conjIntro (.impIntro ?_)
    (.impIntro (.impIntro (.impIntro ?_))))))
  · let Δ := Check.Cells.tree G w.s w.y src w.x w.c :: H
    have e : Proof Δ (.eq src (tagTerm 10 sl)) := .logical (.premise (.succ (.succ (.succ .zero))))
    have d : Proof Δ (.eq dst (tagTerm 10 dl)) := .logical (.premise (.succ (.succ .zero)))
    have old : Proof Δ (Check.Cells.tree G w.s w.y src w.x w.c) := .logical (.premise .zero)
    have kid := Parametric.object (Parametric.relabel (.refl _) e (.refl _) old)
    have L : Proof Δ (claim G k ρ (w.bind false) sl dl a) := .logical (.premise (.succ .zero))
    have l := L.conjLeft.impElim (.conjRight (.conjRight kid))
    exact castGuard (G := G) d (.conjLeft kid) (TagReturn.packObject (k := G) (Cert.pointer w.c) .zero (.conjLeft (.conjRight kid)) l)
  · let Δ := MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c ::
      Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c :: Formula.eq (Env.obj w.y) (Env.obj w.v) :: H
    have e : Proof Δ (.eq src (tagTerm 10 sl)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
    have d : Proof Δ (.eq dst (tagTerm 10 dl)) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
    have old : Proof Δ (Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c) := .logical (.premise (.succ .zero))
    have ok : Proof Δ (MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c) := .logical (.premise .zero)
    have env : Proof Δ (.eq (Env.obj w.y) (Env.obj w.v)) := .logical (.premise (.succ (.succ .zero)))
    have L : Proof Δ (claim G k ρ (w.bind false) sl dl a) := .logical (.premise (.succ (.succ (.succ .zero))))
    have tree := Parametric.relabel (.refl _) e (.refl _) old
    have child := Proof.impElim (.conjLeft (.conjRight (.conjRight (MobilePair.Tree.read tree ok)))) (headEq _ _)
    have body := ((L.conjRight.impElim (NumericLift.extendObjects false _ env)).impElim
      (.conjRight (.conjRight (Parametric.object tree)))).impElim child
    exact MobilePair.Tree.make _ _ (.conjIntro (inactiveAt (j := 1) d (by decide))
      (.conjIntro (inactiveAt d (by decide))
        (.conjIntro (.impIntro (PRA.under _ body)) (inactiveAt d (by decide)))))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
theorem objBound (G : TagReturn.Guard) (k : Nat) (ρ : Program 2)
    {w : Aux.F → Frame n} {src dst sl dl a : Aux.F → Term n}
    (hw : Frame.Small w) (hsrc : Small src) (hdst : Small dst) (hsl : Small sl) (hdl : Small dl) (ha : Small a) :
    Der (fun A => obj G k ρ (w A) (src A) (dst A) (sl A) (dl A) (a A)) := by
  let σ (A : Aux.F) : Fin 16 → Term n :=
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
    Fin.cases (dl A) (
    Fin.cases (a A) (Fin.elim0))))))))))))))))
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
    Fin.cases hdl (
    Fin.cases ha (fun i => Fin.elim0 i))))))))))))))))
  have p := Der.fixed (σ := σ) (objProof G k ρ ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10⟩
    (.var 11) (.var 12) (.var 13) (.var 14) (.var 15)) h
  simp only [obj,Formula.subst,claimSub,buildSub,leftSub,rightSub,bindSub,
    joinCode,tagTerm,Travel.pair,TreeScan.push,History.numberSubst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  simp only [Frame.sub,Term.subst] at p
  exact p


def num (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n)
    (src dst sl dl a : Term n) :=
  Formula.imp (.eq src (tagTerm 11 sl)) (.imp (.eq dst (tagTerm 11 dl))
    (.imp (claim G k ρ (w.bind true) sl dl a)
      (claim G k ρ w src dst (build w dst a .zero))))

def numProof (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n)
    (src dst sl dl a : Term n) : Proof [] (num G k ρ w src dst sl dl a) := by
  let H := [claim G k ρ (w.bind true) sl dl a,
    Formula.eq dst (tagTerm 11 dl),.eq src (tagTerm 11 sl)]
  refine .impIntro (.impIntro (.impIntro (.conjIntro (.impIntro ?_)
    (.impIntro (.impIntro (.impIntro ?_))))))
  · let Δ := Check.Cells.tree G w.s w.y src w.x w.c :: H
    have e : Proof Δ (.eq src (tagTerm 11 sl)) := .logical (.premise (.succ (.succ (.succ .zero))))
    have d : Proof Δ (.eq dst (tagTerm 11 dl)) := .logical (.premise (.succ (.succ .zero)))
    have old : Proof Δ (Check.Cells.tree G w.s w.y src w.x w.c) := .logical (.premise .zero)
    have kid := Parametric.number (Parametric.relabel (.refl _) e (.refl _) old)
    have L : Proof Δ (claim G k ρ (w.bind true) sl dl a) := .logical (.premise (.succ .zero))
    have l := L.conjLeft.impElim (.conjRight kid)
    exact castGuard (G := G) d (.conjLeft kid) (TagReturn.packNumber (k := G) (Cert.pointer w.c) .zero l)
  · let Δ := MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c ::
      Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c :: Formula.eq (Env.obj w.y) (Env.obj w.v) :: H
    have e : Proof Δ (.eq src (tagTerm 11 sl)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
    have d : Proof Δ (.eq dst (tagTerm 11 dl)) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
    have old : Proof Δ (Parametric.valid ρ w.N w.p w.s w.log w.y src w.x w.c) := .logical (.premise (.succ .zero))
    have ok : Proof Δ (MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c) := .logical (.premise .zero)
    have env : Proof Δ (.eq (Env.obj w.y) (Env.obj w.v)) := .logical (.premise (.succ (.succ .zero)))
    have L : Proof Δ (claim G k ρ (w.bind true) sl dl a) := .logical (.premise (.succ (.succ (.succ .zero))))
    have tree := Parametric.relabel (.refl _) e (.refl _) old
    have child := Proof.impElim (.conjRight (.conjRight (.conjRight (MobilePair.Tree.read tree ok)))) (headEq _ _)
    have body := ((L.conjRight.impElim (NumericLift.extendObjects true _ env)).impElim
      (.conjRight (Parametric.number tree))).impElim child
    exact MobilePair.Tree.make _ _ (.conjIntro (inactiveAt (j := 1) d (by decide))
      (.conjIntro (inactiveAt d (by decide))
        (.conjIntro (inactiveAt d (by decide)) (.impIntro (PRA.under _ body)))))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
theorem numBound (G : TagReturn.Guard) (k : Nat) (ρ : Program 2)
    {w : Aux.F → Frame n} {src dst sl dl a : Aux.F → Term n}
    (hw : Frame.Small w) (hsrc : Small src) (hdst : Small dst) (hsl : Small sl) (hdl : Small dl) (ha : Small a) :
    Der (fun A => num G k ρ (w A) (src A) (dst A) (sl A) (dl A) (a A)) := by
  let σ (A : Aux.F) : Fin 16 → Term n :=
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
    Fin.cases (dl A) (
    Fin.cases (a A) (Fin.elim0))))))))))))))))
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
    Fin.cases hdl (
    Fin.cases ha (fun i => Fin.elim0 i))))))))))))))))
  have p := Der.fixed (σ := σ) (numProof G k ρ ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10⟩
    (.var 11) (.var 12) (.var 13) (.var 14) (.var 15)) h
  simp only [num,Formula.subst,claimSub,buildSub,leftSub,rightSub,bindSub,
    joinCode,tagTerm,Travel.pair,TreeScan.push,History.numberSubst,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  simp only [Frame.sub,Term.subst] at p
  exact p

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
