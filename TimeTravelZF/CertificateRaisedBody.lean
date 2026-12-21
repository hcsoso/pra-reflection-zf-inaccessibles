import TimeTravelZF.CertificateArchiveUnder

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000

open Template (HistoryRow Row pairMove)
open FamilyCode (presence inner)
open Walk (Action)
open Inaccessible.Induction (language)
open TreeScan.Travel (mem)


open Template.Standard (skip)
open Pattern (extend)
open PRA.Specialize
open Inaccessible.Induction (Stored.valid Stored.wkValid)
variable {g : Term 2}

def raisedAnswer := Term.binary Shift.form answerBody .one

def raisedAnswerOk : Proof hypotheses
    (well (.unary .succ (.unary .succ (inner width))) raisedAnswer) := by
  let w := inner width
  have e : Proof hypotheses (.eq (.binary .add w .one) (.unary .succ w)) :=
    (addSucc w .zero).eqTrans (mapOne .succ (addZero w))
  have ok : Proof hypotheses (well (.unary .succ w) answerBody) :=
    AnswerCode.answerSafe ClaimCode.safe w (.var 1)
  have a := (Lifting.run (Δ := hypotheses) Lifting.localStep w .one answerBody).conjRight.conjRight.impElim
    ((mapTwo Sentence.valid (.refl answerBody) e).eqTrans ok)
  exact (mapTwo Sentence.valid (.refl _) (mapOne .succ e.symmEq)).eqTrans a

def liftedSlots := extend (Layout.slotsFor k z.input)
def liftedTerm (t : Term 30) := (z.frame k P).expr (z.liftedSlots k 0) t
def atNumber (t : Term 30) := instanceOf raisedAnswer (z.liftedTerm k P t)
def numberAbsent (t : Term 30) := (prior (z.ordinaryAtFrame k P) t).neg

def atNumberOk (t : Term 30) :
    Proof hypotheses (well (.unary .succ (inner width)) (z.atNumber k P.guarded t)) := by
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have a := (z.frame k P.guarded).exprOk (z.guardedFrame k P) _ (v.up.valid 0) t
  exact Instancing.preserves raisedAnswerOk a

def raisedBody :=
  let S := z.frame k P
  let σ := extend (z.liftedSlots k)
  arrow (S.form σ (presence.rename skip))
    (arrow (S.form σ ((z.entryPrefix k P).rename skip)) raisedAnswer)

def liftLogged :
    Proof hypotheses (.eq (raisedGoal (cons (.numeral 4) (z.loggedBody k P)))
      (cons (.numeral 4) (z.raisedBody k P))) := by
  let S := z.frame k P
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have a := S.skipEq v.stable presence
  have b := S.skipEq v.stable (z.entryPrefix k P)
  exact (Action.binder .shift 3 (by decide) .zero (z.loggedBody k P)).eqTrans
    (mapTwo .nodeCode (.refl _) ((Action.connective .shift 2 (by decide) (by decide) .one _ _).eqTrans
      (pairMove 3 a ((Action.connective .shift 2 (by decide) (by decide) .one _ _).eqTrans
        (pairMove 3 b (.refl raisedAnswer))))))

theorem liftedPresence (t : Term 30) :
    (presence.rename skip).instantiate t = mem (rise (.var (n := 29) 10)) t := by
  simp only [presence,mem,Formula.rename,Term.rename_binary,Term.rename_one,Formula.instantiate,
    Formula.subst,Term.subst_binary,Term.subst_one,Term.rename,Term.subst,skip,Fin.cases_zero]
  rfl

theorem liftedAbsent (t : Term 30) :
    ((z.entryPrefix k P).rename skip).instantiate t = z.numberAbsent k P t := by
  simp only [entryPrefix,numberAbsent,Inaccessible.Induction.Provenance.prior,Formula.neg,Formula.rename,Formula.instantiate,
    Formula.subst,Term.rename_binary,Term.rename_one,Term.rename_zero,Term.subst_binary,
    Term.subst_one,Term.subst_zero,Term.rename,Term.subst,skip,Fin.cases_zero]

def openRaised (t : Term 30) :
    let S := z.frame k P
    let σ := z.liftedSlots k
    Proof hypotheses (.eq (instanceOf (z.raisedBody k P) (z.liftedTerm k P t))
      (arrow (S.form σ (mem (rise (.var (n := 29) 10)) t))
        (arrow (S.form σ (z.numberAbsent k P t)) (z.atNumber k P t)))) := by
  let S := z.frame k P
  let σ := z.liftedSlots k
  let r := Action.inst (z.liftedTerm k P t)
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have fit := S.instFits v.up.stable t
  have a := fit.formula (presence.rename skip)
  have b := fit.formula ((z.entryPrefix k P).rename skip)
  change Proof hypotheses (.eq _ (S.form σ ((presence.rename skip).instantiate t))) at a
  change Proof hypotheses (.eq _ (S.form σ (((z.entryPrefix k P).rename skip).instantiate t))) at b
  rw [liftedPresence] at a
  rw [liftedAbsent] at b
  exact (Action.instanceEq _ _).eqTrans ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans
    (pairMove 3 a ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans
      (pairMove 3 b (Action.instanceEq _ _).symmEq))))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields