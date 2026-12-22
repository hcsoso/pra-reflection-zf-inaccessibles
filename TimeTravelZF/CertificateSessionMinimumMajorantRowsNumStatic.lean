import TimeTravelZF.CertificateSessionMinimumMajorantRowsTag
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

open Script.Scan Lowering
open Rename

def incRule (lo hi : Program 2) (j : Nat) (a w x : Term n) :=
  Formula.imp (.eq (Partial.atCode lo hi a w) (tagTerm j x))
    (.eq (Partial.atCode lo hi (tagTerm 2 a) w) (incAt j x))

def incRuleProof (lo hi : Program 2) (j : Nat) (a w x : Term n) :
    Proof [] (incRule lo hi j a w x) := by
  let X := Formula.eq (Partial.atCode lo hi a w) (tagTerm j x)
  have e : Proof [X] X := .logical (.premise .zero)
  have k := Partial.index (Δ := [X]) lo hi 2 a w
  have u := Partial.get (Partial.data (Δ := [X]) lo hi 2 a w) (bodySmaller _ _)
  have r := u.eqTrans e
  refine .impIntro ((courseEquation (Partial.step lo hi) _ w).eqTrans
    (skipLt 1 1 _ k (skipLt 2 0 _ k (takeLt 2 _ k ?_))))
  cases j with
  | zero =>
    exact takeZero _ _ _ _ ((Script.Scan.firstEq r).eqTrans (headEq _ _))
      (fixedEq 0 (unaryComp .succ _ _ ((Script.Scan.moreEq r).eqTrans (tailEq _ _))))
  | succ j => exact takeSucc _ _ _ _ ((Script.Scan.firstEq r).eqTrans (headEq _ _)) (fixedEq 2 r)

def combineRule (lo hi : Program 2) (m : Bool) (j k : Nat) (a b w x y : Term n) :=
  Formula.imp (.eq (Partial.atCode lo hi a w) (tagTerm j x))
    (.imp (.eq (Partial.atCode lo hi b w) (tagTerm k y))
      (.eq (Partial.atCode lo hi (joinCode (Partial.key m) a b) w) (combineAt m j k x y)))

def combineRuleProof (lo hi : Program 2) (m : Bool) (j k : Nat) (a b w x y : Term n) :
    Proof [] (combineRule lo hi m j k a b w x y) := by
  let X := Formula.eq (Partial.atCode lo hi a w) (tagTerm j x)
  let Y := Formula.eq (Partial.atCode lo hi b w) (tagTerm k y)
  have e : Proof [Y,X] X := .logical (.premise (.succ .zero))
  have f : Proof [Y,X] Y := .logical (.premise .zero)
  let ys := Partial.inputs lo hi (joinCode (Partial.key m) a b) w
  have test := Partial.index (Δ := [Y,X]) lo hi (Partial.key m) (.binary .pairCode a b) w
  have p := Partial.data (Δ := [Y,X]) lo hi (Partial.key m) (.binary .pairCode a b) w
  have l := Partial.get ((unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have r := Partial.get ((unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  have h := l.eqTrans e
  have t := r.eqTrans f
  have out {u v : Program 3} (g : Proof [Y,X] (.eq (.app u ys) (tagTerm j x)))
      (q : Proof [Y,X] (.eq (.app v ys) (tagTerm k y))) :
      Proof [Y,X] (.eq (.app (combineP m u v) ys) (combineAt m j k x y)) := by
    have node := fixedEq (Partial.key m) (binaryComp .pairCode _ _ ys g q)
    cases j with
    | succ j => exact takeSucc _ _ _ ys ((Script.Scan.firstEq g).eqTrans (headEq _ _)) node
    | zero =>
      refine takeZero _ _ _ ys ((Script.Scan.firstEq g).eqTrans (headEq _ _)) ?_
      cases k with
      | succ k => exact takeSucc _ _ _ ys ((Script.Scan.firstEq q).eqTrans (headEq _ _)) node
      | zero => exact takeZero _ _ _ ys ((Script.Scan.firstEq q).eqTrans (headEq _ _)) (fixedEq 0
          (binaryComp (op m) _ _ ys ((Script.Scan.moreEq g).eqTrans (tailEq _ _)) ((Script.Scan.moreEq q).eqTrans (tailEq _ _))))
  have z := out h t
  refine .impIntro (.impIntro ((courseEquation (Partial.step lo hi) _ w).eqTrans ?_))
  cases m
  · exact skipLt 1 2 _ test (skipLt 2 1 _ test (skipLt 3 0 _ test (takeLt 3 _ test z)))
  · exact skipLt 1 3 _ test (skipLt 2 2 _ test (skipLt 3 1 _ test (skipLt 4 0 _ test z)))

set_option linter.unusedSimpArgs false in
theorem incFixed (lo hi : Program 2) (j : Nat) {a w x : Aux.F → Term n}
    (ha : Small a) (hw : Small w) (hx : Small x) :
    Der (fun A => incRule lo hi j (a A) (w A) (x A)) := by
  let σ (A : Aux.F) : Fin 3 → Term n :=
    Fin.cases (a A) (Fin.cases (w A) (Fin.cases (x A) (Fin.elim0)))
  have h : ∀ i, Small (fun A => σ A i) :=
    Fin.cases ha (Fin.cases hw (Fin.cases hx (fun i => Fin.elim0 i)))
  have p := Der.fixed (σ := σ) (incRuleProof lo hi j (.var 0) (.var 1) (.var 2)) h
  simp only [incRule,Formula.subst,Partial.atCode,incAt,apply_ite,joinCode,tagTerm,Travel.pair,TreeScan.push,
    History.numberSubst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p ⊢
  exact p

set_option linter.unusedSimpArgs false in
theorem combineFixed (lo hi : Program 2) (m : Bool) (j k : Nat) {a b w x y : Aux.F → Term n}
    (ha : Small a) (hb : Small b) (hw : Small w) (hx : Small x) (hy : Small y) :
    Der (fun A => combineRule lo hi m j k (a A) (b A) (w A) (x A) (y A)) := by
  let σ (A : Aux.F) : Fin 5 → Term n :=
    Fin.cases (a A) (Fin.cases (b A) (Fin.cases (w A) (Fin.cases (x A) (Fin.cases (y A) (Fin.elim0)))))
  have h : ∀ i, Small (fun A => σ A i) :=
    Fin.cases ha (Fin.cases hb (Fin.cases hw (Fin.cases hx (Fin.cases hy (fun i => Fin.elim0 i)))))
  have p := Der.fixed (σ := σ) (combineRuleProof lo hi m j k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) h
  simp only [combineRule,Formula.subst,Partial.atCode,combineAt,apply_ite,joinCode,tagTerm,Travel.pair,TreeScan.push,
    History.numberSubst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p ⊢
  exact p

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
