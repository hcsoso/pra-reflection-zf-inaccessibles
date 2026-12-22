import TimeTravelZF.CertificateSessionMinimumMajorantRowsRules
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



def inner (w : Frame n) := { w with
  y := Env.extended true (Minimum.frame w.y w.v) (lhs w.x)
  v := Minimum.frame w.y (lhs w.x)
  x := rhs (rhs w.x)
  c := rhs (lhs w.c) }

def guardOut (G : TagReturn.Guard) (w : Frame n) (lo dst tree : Term n) :=
  Formula.imp (Check.Cells.tree G w.s (Minimum.frame w.y w.v) (tagTerm 11 lo) w.x w.c)
    (Check.Cells.tree G w.s (Minimum.frame w.y (lhs w.x)) dst (rhs (rhs w.x)) tree)

def mobileOut (k : Nat) (ρ : Program 2) (w : Frame n) (lo tree : Term n) :=
  Formula.imp (Parametric.valid ρ w.N w.p w.s w.log (Minimum.frame w.y w.v) (tagTerm 11 lo) w.x w.c)
    (.imp (MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c)
      (MobilePair.Tree.ok k w.labels w.tape w.bound w.s tree))

def finish (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n) (lo src dst tree : Term n) :=
  Formula.imp (.eq lo (joinCode 9 (val (form (.lt (.var 0) (.var 1)))) src))
    (.imp (claim G k ρ (inner w) src dst tree)
      (.conj (guardOut G w lo dst tree) (mobileOut k ρ w lo tree)))

def finishProof (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame n)
    (lo src dst tree : Term n) : Proof [] (finish G k ρ w lo src dst tree) := by
  let eq := Formula.eq lo (joinCode 9 (val (form (.lt (.var 0) (.var 1)))) src)
  let X := claim G k ρ (inner w) src dst tree
  refine .impIntro (.impIntro (.conjIntro (.impIntro ?_) (.impIntro (.impIntro ?_))))
  · let old := Check.Cells.tree G w.s (Minimum.frame w.y w.v) (tagTerm 11 lo) w.x w.c
    have e : Proof [old,X,eq] eq := .logical (.premise (.succ (.succ .zero)))
    have c : Proof [old,X,eq] X := .logical (.premise (.succ .zero))
    have o : Proof [old,X,eq] old := .logical (.premise .zero)
    have pair₀ := Proof.conjRight (Parametric.number o)
    have top := Parametric.relabel (.refl _) e (.refl _) pair₀
    have kids := Proof.conjRight (Parametric.split top)
    exact c.conjLeft.impElim
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))
  · let old := Parametric.valid ρ w.N w.p w.s w.log (Minimum.frame w.y w.v) (tagTerm 11 lo) w.x w.c
    let ok := MobilePair.Tree.ok k w.labels w.tape w.bound w.s w.c
    have e : Proof [ok,old,X,eq] eq := .logical (.premise (.succ (.succ (.succ .zero))))
    have c : Proof [ok,old,X,eq] X := .logical (.premise (.succ (.succ .zero)))
    have o : Proof [ok,old,X,eq] old := .logical (.premise (.succ .zero))
    have p : Proof [ok,old,X,eq] ok := .logical (.premise .zero)
    have pair₀ := Proof.conjRight (Parametric.number o)
    have top := Parametric.relabel (.refl _) e (.refl _) pair₀
    have kids := Proof.conjRight (Parametric.split top)
    have body := Proof.impElim (.conjRight (.conjRight (.conjRight (MobilePair.Tree.read o p)))) (headEq _ _)
    have both := Proof.impElim (.conjLeft (.conjRight (MobilePair.Tree.read top body))) (headEq _ _)
    exact ((c.conjRight.impElim
      (NumericLift.extendObjects true (lhs w.x) (.conjLeft (Env.extendEq true w.y w.v)))).impElim
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids))).impElim (.conjRight both)

theorem innerSub {m : Nat} (w : Frame m) (σ : Fin m → Term n) :
    (inner w).sub σ = inner (w.sub σ) := by
  simp only [inner,Frame.sub,Minimum.frame,Env.extended,lhs,rhs,tl,Term.subst_binary,Term.subst_unary]

set_option linter.unusedSimpArgs false in
theorem guardOutSub {m : Nat} (G : TagReturn.Guard) (w : Frame m) (lo dst t : Term m) (σ : Fin m → Term n) :
    (guardOut G w lo dst t).subst σ = guardOut G (w.sub σ) (lo.subst σ) (dst.subst σ) (t.subst σ) := by
  (subst_formulas guardOut Check.Cells.tree Parametric.valid Minimum.frame)
  all_goals simp only [Frame.sub,History.numberSubst,Travel.pair,TreeScan.push,Travel.size,
    lhs,rhs,tl,fst,snd,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

set_option linter.unusedSimpArgs false in
theorem mobileOutSub {m : Nat} (k : Nat) (ρ : Program 2) (w : Frame m) (lo t : Term m) (σ : Fin m → Term n) :
    (mobileOut k ρ w lo t).subst σ = mobileOut k ρ (w.sub σ) (lo.subst σ) (t.subst σ) := by
  (subst_formulas mobileOut MobilePair.Tree.ok Parametric.valid Minimum.frame)
  all_goals simp only [Frame.sub,History.numberSubst,Travel.pair,TreeScan.push,Travel.size,
    lhs,rhs,tl,fst,snd,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 12000000 in
theorem finishBound (G : TagReturn.Guard) (k : Nat) (ρ : Program 2)
    {w : Aux.F → Frame n} {lo src dst tree : Aux.F → Term n}
    (hw : Frame.Small w) (hlo : Small lo) (hsrc : Small src) (hdst : Small dst) (htree : Small tree) :
    Der (fun A => finish G k ρ (w A) (lo A) (src A) (dst A) (tree A)) := by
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
    Fin.cases (lo A) (
    Fin.cases (src A) (
    Fin.cases (dst A) (
    Fin.cases (tree A) (Fin.elim0)))))))))))))))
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
    Fin.cases hlo (
    Fin.cases hsrc (
    Fin.cases hdst (
    Fin.cases htree (fun i => Fin.elim0 i)))))))))))))))
  have p := Der.fixed (σ := σ) (finishProof G k ρ ⟨.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6,.var 7,.var 8,.var 9,.var 10⟩
    (.var 11) (.var 12) (.var 13) (.var 14)) h
  simp only [finish,Formula.subst,claimSub,buildSub,leftSub,rightSub,bindSub,
    joinCode,tagTerm,Travel.pair,TreeScan.push,History.numberSubst,val,innerSub,guardOutSub,mobileOutSub,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  simp only [Frame.sub,Term.subst] at p
  exact p

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
