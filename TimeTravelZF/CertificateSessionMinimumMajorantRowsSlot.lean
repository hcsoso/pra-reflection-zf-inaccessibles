import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumCase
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

def liveSlot (i d ns q : Term n) :=
  Formula.imp (.eq (.binary .add (.unary .succ i) q) d)
    (.eq (.binary Partial.closeCode (tagTerm 0 i) (.binary .pairCode d ns))
      (tagTerm 1 i))

def liveSlotProof (i d ns q : Term n) : Proof [] (liveSlot i d ns q) := by
  let X := Formula.eq (.binary .add (.unary .succ i) q) d
  refine .impIntro ?_
  have sum : Proof [X] X := .logical (.premise .zero)
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (.binary .pairCode d ns) Fin.elim0)
  have e : Proof [X] (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have f : Proof [X] (.eq (.app (.proj 1) ys) (.binary .pairCode d ns)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys f).eqTrans (pairFields.left _ _)
  have diff := binaryComp .sub _ _ ys l e
  refine (lowEq protectSlot zeroSlot _ _).eqTrans ?_
  have live := diffLive (fitOfGap sum)
  exact takeSucc _ _ _ ys (diff.eqTrans (.impElim (zeroCases _) live)) (fixedEq 1 e)

set_option linter.unusedSimpArgs false in
theorem liveSlotBound  {i d ns q : Aux.F → Term n}
    (hi : Small i) (hd : Small d) (hns : Small ns) (hq : Small q) :
    Der (fun A => liveSlot (i A) (d A) (ns A) (q A)) := by
  let σ (A : Aux.F) : Fin 4 → Term n :=
    Fin.cases (i A) (Fin.cases (d A) (Fin.cases (ns A) (Fin.cases (q A) (Fin.elim0))))
  have h : ∀ i, Small (fun A => σ A i) :=
    Fin.cases hi (Fin.cases hd (Fin.cases hns (Fin.cases hq (fun i => Fin.elim0 i))))
  have p := Der.fixed (σ := σ) (liveSlotProof (.var 0) (.var 1) (.var 2) (.var 3)) h
  simp only [liveSlot,Formula.subst,joinCode,tagTerm,Travel.pair,TreeScan.push,
    History.numberSubst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  exact p


def deadSlot (i d ns q : Term n) :=
  Formula.imp (.eq (.binary .add d q) i)
    (.eq (.binary Partial.closeCode (tagTerm 0 i) (.binary .pairCode d ns))
      (tagTerm 0 (.binary getDefault ns q)))

def deadSlotProof (i d ns q : Term n) : Proof [] (deadSlot i d ns q) := by
  let X := Formula.eq (.binary .add d q) i
  refine .impIntro ?_
  have sum : Proof [X] X := .logical (.premise .zero)
  let ys : Fin 2 → Term n := Fin.cases i (Fin.cases (.binary .pairCode d ns) Fin.elim0)
  have e : Proof [X] (.eq (.app (.proj 0) ys) i) := .equation (.proj 0 ys)
  have f : Proof [X] (.eq (.app (.proj 1) ys) (.binary .pairCode d ns)) := .equation (.proj 1 ys)
  have l := (unaryComp .leftCode _ ys f).eqTrans (pairFields.left _ _)
  have r := (unaryComp .rightCode _ ys f).eqTrans (pairFields.right _ _)
  have diff := binaryComp .sub _ _ ys l e
  refine (lowEq protectSlot zeroSlot _ _).eqTrans ?_
  have out := (binaryComp .sub _ _ ys e l).eqTrans
    ((mapTwo .sub sum.symmEq (.refl _)).eqTrans (cancelFirst _ _))
  exact takeZero _ _ _ ys (diff.eqTrans (Commute.boundZero (fitOfGap sum)))
    (fixedEq 0 (binaryComp getDefault _ _ ys r out))

set_option linter.unusedSimpArgs false in
theorem deadSlotBound  {i d ns q : Aux.F → Term n}
    (hi : Small i) (hd : Small d) (hns : Small ns) (hq : Small q) :
    Der (fun A => deadSlot (i A) (d A) (ns A) (q A)) := by
  let σ (A : Aux.F) : Fin 4 → Term n :=
    Fin.cases (i A) (Fin.cases (d A) (Fin.cases (ns A) (Fin.cases (q A) (Fin.elim0))))
  have h : ∀ i, Small (fun A => σ A i) :=
    Fin.cases hi (Fin.cases hd (Fin.cases hns (Fin.cases hq (fun i => Fin.elim0 i))))
  have p := Der.fixed (σ := σ) (deadSlotProof (.var 0) (.var 1) (.var 2) (.var 3)) h
  simp only [deadSlot,Formula.subst,joinCode,tagTerm,Travel.pair,TreeScan.push,
    History.numberSubst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  exact p

theorem varBound {i d : Aux.F → Nat} {ns : Aux.F → Term n}
    (hi : Below i) (hd : Below d) (hs : Small ns) :
    Equal (fun A => .binary Partial.closeCode (val (num (.var (i A)))) (Partial.request (d A) (ns A)))
      (fun A => Partial.encode (atDepth (d A) (ns A) (i A))) := by
  have start := Equal.binary Partial.closeCode (readTag 0 (literalReads (n := n) hi)).out
    (.refl (bin .pairCode (numeralSmall hd) hs))
  apply Equal.trans start
  apply eqOfDer
  apply branches (fun A => i A < d A)
  · intro r hr lt
    have a := pull hi hr
    have b := pull hd hr
    have c : Below (fun A => d (r A) - (i (r A) + 1)) := b.congr (fun _ => Nat.sub_le ..)
    have sum := sumEq (n := n) (i := fun A => i (r A) + 1) (a.apply .next) c
    have e := sum.changeRight (z := fun A => .numeral (d (r A)))
      (fun A => congrArg Term.numeral (Nat.add_sub_of_le (lt A)))
    have p := liveSlotBound (numeralSmall a) (numeralSmall b)
      (ns := fun A => ns (r A)) (pull hs hr) (numeralSmall c)
    simp only [atDepth,ite_eq_left (lt _)]
    exact useLaw p e.cert
  · intro r hr ge
    have a := pull hi hr
    have b := pull hd hr
    have c : Below (fun A => i (r A) - d (r A)) := a.congr (fun _ => Nat.sub_le ..)
    have sum := sumEq (n := n) b c
    have e := sum.changeRight (z := fun A => .numeral (i (r A)))
      (fun A => congrArg Term.numeral (Nat.add_sub_of_le (Nat.le_of_not_gt (ge A))))
    have p := deadSlotBound (numeralSmall a) (numeralSmall b)
      (ns := fun A => ns (r A)) (pull hs hr) (numeralSmall c)
    simp only [atDepth,ite_eq_right (ge _)]
    exact useLaw p e.cert

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
