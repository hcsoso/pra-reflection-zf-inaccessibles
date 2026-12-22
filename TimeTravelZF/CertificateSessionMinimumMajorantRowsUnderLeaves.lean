import TimeTravelZF.CertificateSessionMinimumMajorantRowsSlot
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
set_option maxHeartbeats 250000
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

namespace Under
def keepProof (a w : Term n) : Proof [] (.eq (.binary fillCode (tagTerm 0 a) w) (tagTerm 0 a)) := by
  let ys : Fin 2 → Term n := Fin.cases a (Fin.cases w Fin.elim0)
  exact (lowEq keepValue replaceIndex a w).eqTrans (fixedEq 0 (.equation (.proj 0 ys)))

theorem keepBound {a w : Aux.F → Term n}
    (ha : Small a)
    (hw : Small w) :
    Der (fun A => .eq (.binary fillCode (tagTerm 0 (a A)) (w A)) (tagTerm 0 (a A))) := by
  let σ : Aux.F → Fin 2 → Term n := fun A => (Fin.cases (a A) (Fin.cases (w A) Fin.elim0))
  have p := Der.fixed (σ := σ) (keepProof (.var 0) (.var 1))
    (Fin.cases ha (Fin.cases hw (fun j => Fin.elim0 j)))
  simpa only [tagTerm,Env.get,TreeScan.push,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

def hitProof (i v : Term n) : Proof [] (.eq (.binary fillCode (tagTerm 1 i) (.binary .pairCode i v)) (tagTerm 0 v)) := by
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (.binary .pairCode i v) Fin.elim0)
  have e : Proof [] (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have f : Proof [] (.eq (.app (.proj 1) ys) (.binary .pairCode i v)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys f).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys f).eqTrans (pairFields.right _ _)
  refine (highEq keepValue replaceIndex i _).eqTrans ?_
  exact Orient.selectYes (Orient.equalYes e l) (fixedEq 0 r)

theorem hitBound {i v : Aux.F → Term n}
    (hi : Small i)
    (hv : Small v) :
    Der (fun A => .eq (.binary fillCode (tagTerm 1 (i A)) (.binary .pairCode (i A) (v A))) (tagTerm 0 (v A))) := by
  let σ : Aux.F → Fin 2 → Term n := fun A => (Fin.cases (i A) (Fin.cases (v A) Fin.elim0))
  have p := Der.fixed (σ := σ) (hitProof (.var 0) (.var 1))
    (Fin.cases hi (Fin.cases hv (fun j => Fin.elim0 j)))
  simpa only [tagTerm,Env.get,TreeScan.push,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

def missProof (i d v q : Term n) : Proof [] (.imp (.eq (.binary .add (.unary .succ i) q) d) (.eq (.binary fillCode (tagTerm 1 i) (.binary .pairCode d v)) (tagTerm 1 i))) := by
  let X := Formula.eq (.binary .add (.unary .succ i) q) d
  refine .impIntro ?_
  have sum : Proof [X] X := .logical (.premise .zero)
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (.binary .pairCode d v) Fin.elim0)
  have e : Proof [X] (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have f : Proof [X] (.eq (.app (.proj 1) ys) (.binary .pairCode d v)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys f).eqTrans (pairFields.left _ _)
  refine (highEq keepValue replaceIndex i _).eqTrans ?_
  refine Orient.selectNo (Orient.equalNo e l ?_) (fixedEq 1 e)
  refine .impIntro ?_
  have eq : Proof (.eq i d :: [X]) (.eq i d) := .logical (.premise .zero)
  have gap : Proof (.eq i d :: [X]) X := .logical (.premise (.succ .zero))
  exact .impElim (diffLive (fitOfGap gap)) (Commute.boundZero (replaceBound eq.symmEq (.refl _) (withinSelf d)))

theorem missBound {i d v q : Aux.F → Term n}
    (hi : Small i)
    (hd : Small d)
    (hv : Small v)
    (hq : Small q) :
    Der (fun A => .imp (.eq (.binary .add (.unary .succ (i A)) (q A)) (d A)) (.eq (.binary fillCode (tagTerm 1 (i A)) (.binary .pairCode (d A) (v A))) (tagTerm 1 (i A)))) := by
  let σ : Aux.F → Fin 4 → Term n := fun A => (Fin.cases (i A) (Fin.cases (d A) (Fin.cases (v A) (Fin.cases (q A) Fin.elim0))))
  have p := Der.fixed (σ := σ) (missProof (.var 0) (.var 1) (.var 2) (.var 3))
    (Fin.cases hi (Fin.cases hd (Fin.cases hv (Fin.cases hq (fun j => Fin.elim0 j)))))
  simpa only [tagTerm,Env.get,TreeScan.push,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

def firstProof (v z : Term n) : Proof [] (.eq v (Env.get (TreeScan.push v z) .zero)) := by
  exact (Env.first v z).symmEq

theorem firstBound {v z : Aux.F → Term n}
    (hv : Small v)
    (hz : Small z) :
    Der (fun A => .eq (v A) (Env.get (TreeScan.push (v A) (z A)) .zero)) := by
  let σ : Aux.F → Fin 2 → Term n := fun A => (Fin.cases (v A) (Fin.cases (z A) Fin.elim0))
  have p := Der.fixed (σ := σ) (firstProof (.var 0) (.var 1))
    (Fin.cases hv (Fin.cases hz (fun j => Fin.elim0 j)))
  simpa only [tagTerm,Env.get,TreeScan.push,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

def laterProof (v z i : Term n) : Proof [] (.eq (Env.get z i) (Env.get (TreeScan.push v z) (.unary .succ i))) := by
  exact (Env.next v z i).symmEq

theorem laterBound {v z i : Aux.F → Term n}
    (hv : Small v)
    (hz : Small z)
    (hi : Small i) :
    Der (fun A => .eq (Env.get (z A) (i A)) (Env.get (TreeScan.push (v A) (z A)) (.unary .succ (i A)))) := by
  let σ : Aux.F → Fin 3 → Term n := fun A => (Fin.cases (v A) (Fin.cases (z A) (Fin.cases (i A) Fin.elim0)))
  have p := Der.fixed (σ := σ) (laterProof (.var 0) (.var 1) (.var 2))
    (Fin.cases hv (Fin.cases hz (Fin.cases hi (fun j => Fin.elim0 j))))
  simpa only [tagTerm,Env.get,TreeScan.push,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

end Under

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
