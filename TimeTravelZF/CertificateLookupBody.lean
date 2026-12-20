import TimeTravelZF.CertificateArchivePayment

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

def answerBody : Term 2 := .unary (AnswerCode.answers ClaimCode.generator) (.var 1)
def entryPrefix : Formula 30 := (prior (z.ordinaryAtFrame k P) (.var 0)).neg
def absent : Formula 29 := (prior (z.ordinaryAtFrame k P) receiverAddress).neg

def loggedBody :=
  let S := z.frame k P
  let σ := Pattern.extend (Layout.slotsFor k z.input)
  arrow (S.form σ presence) (arrow (S.form σ (z.entryPrefix k P)) answerBody)

def archived : ((z.withJournal k P).retained k).Fact k (cons (.numeral 4) (z.loggedBody k P)) := by
  let w := (z.withJournal k P).retained k
  let σ := Layout.slotsFor k z.input
  have v : Slot.formulaPeak presence + 1 ≤ creditWidth :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have e := (z.frame k P).staticForm (Δ := hypotheses) (Pattern.extend σ) presence
    (Nat.le_trans v (Nat.le_trans (frameCredit k) (z.frameSize k P)))
  have t := z.inspectionAgreement k P (frameWidth k)
    (Nat.le_trans (fitsController k) (frameController k)) σ
  exact Row.cast (w.archiveProof k) (mapTwo .nodeCode (.refl _) (pairMove 3 e
    (pairMove 3 (pairMove 3 t (.refl bottom)) (.refl answerBody))))

theorem presenceAt :
    presence.instantiate receiverAddress = located := by
  simp only [presence,located,Formula.instantiate,mem,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst,Fin.cases_zero]
  rfl

theorem absentAt :
    (z.entryPrefix k P).instantiate receiverAddress = z.absent k P := by
  simp only [entryPrefix,absent,Inaccessible.Induction.Provenance.prior,Formula.instantiate,Formula.neg,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_zero,Term.subst,Fin.cases_zero]

def receiverTerm := (z.frame k P).expr (Layout.slotsFor k z.input 0) receiverAddress
def answerAt := instanceOf answerBody (z.receiverTerm k P)

def applyBody :
    let S := z.frame k P
    let σ := Layout.slotsFor k z.input
    Proof hypotheses (.eq (instanceOf (z.loggedBody k P) (z.receiverTerm k P))
      (arrow (S.form σ located) (arrow (S.form σ (z.absent k P)) (z.answerAt k P)))) := by
  let S := z.frame k P
  let σ := Layout.slotsFor k z.input
  let r := Action.inst (z.receiverTerm k P)
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have fit := S.instFits v.stable receiverAddress
  have a := fit.formula presence
  have b := fit.formula (z.entryPrefix k P)
  change Proof hypotheses (.eq _ (S.form σ (presence.instantiate receiverAddress))) at a
  change Proof hypotheses (.eq _ (S.form σ ((z.entryPrefix k P).instantiate receiverAddress))) at b
  rw [presenceAt] at a
  rw [absentAt] at b
  exact (Action.instanceEq _ _).eqTrans ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans
    (pairMove 3 a ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans
      (pairMove 3 b (Action.instanceEq _ _).symmEq))))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
