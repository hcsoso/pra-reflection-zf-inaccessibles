import TimeTravelZF.CertificateRaisedBody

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

def archiveAgreement :
    Proof hypotheses (.eq (z.archive k) (cons (.numeral 4) (z.loggedBody k P))) := by
  let σ := Layout.slotsFor k z.input
  have v : Slot.formulaPeak presence + 1 ≤ creditWidth :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have e := (z.frame k P).staticForm (Δ := hypotheses) (Pattern.extend σ) presence
    (Nat.le_trans v (Nat.le_trans (frameCredit k) (z.frameSize k P)))
  have t := z.inspectionAgreement k P (frameWidth k)
    (Nat.le_trans (fitsController k) (frameController k)) σ
  exact mapTwo .nodeCode (.refl _) (pairMove 3 e
    (pairMove 3 (pairMove 3 t (.refl bottom)) (.refl answerBody)))

def numberLookup (t : Term 30)
    (ctx : Proof hypotheses (envOk (.unary .succ (inner width)) g))
    (file : Row hypotheses (.unary .succ (inner width)) g (raisedGoal (z.archive k))) :
    let S := z.frame k P.guarded
    let σ := z.liftedSlots k
    Row hypotheses (.unary .succ (inner width)) g
      (arrow (S.form σ (mem (rise (.var (n := 29) 10)) t))
        (arrow (S.form σ (z.numberAbsent k P.guarded t)) (z.atNumber k P.guarded t))) := by
  let S := z.frame k P.guarded
  have ok := z.guardedFrame k P
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have wf := arrowOk (S.formulaOk ok v.up (mem (rise (.var (n := 29) 10)) t))
    (arrowOk (S.formulaOk ok v.up (z.numberAbsent k P.guarded t)) (z.atNumberOk k P t))
  have eq := z.openRaised k P.guarded t
  have arg := S.exprOk ok _ (v.up.valid 0) t
  have law := file.cast ((mapTwo Shift.form (z.archiveAgreement k P.guarded) (.refl _)).eqTrans
    (z.liftLogged k P.guarded))
  exact Row.cast ⟨_, specializeRow ctx (Translation.moveWell eq wf) arg law.check⟩ eq

def numberPayment (t : Term 30)
    (G : Template.Ambient hypotheses (.unary .succ (inner width)))
    (file : Row hypotheses (.unary .succ (inner width)) (G.tail 0) (raisedGoal (z.credit k))) :
    let S := z.frame k P.guarded
    let σ := z.liftedSlots k
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0)
      (arrow (S.form σ (mem (rise (.var (n := 29) 10)) t))
        (S.form σ (Inaccessible.Induction.Provenance.funded (z.ordinaryAtFrame k P.guarded) t))) := by
  let S := z.frame k P.guarded
  let σ := Layout.slotsFor k z.input
  let q := z.ordinaryAtFrame k P.guarded
  let A := solvent q (.var (n := 29) 10)
  have ok := z.guardedFrame k P
  have v := Template.Root.fields (Δ₂ := hypotheses) k width z.symbol
  have e := z.creditAgreement k P.guarded (frameWidth k) (frameCredit k) σ
  have b := (S.binders ok).weaken (m := 29) (w := inner width) (e := σ) v A
  have r := file.cast ((mapTwo Shift.form e (.refl _)).eqTrans b.symmEq)
  have law : Procedure S [] (.imp A.weaken (.imp (mem (rise (.var (n := 29) 10)) t)
      (Inaccessible.Induction.Provenance.funded q t))) := by
    unfold A solvent
    rw [Inaccessible.Induction.Stored.wkValid, ← atBalance q t]
    exact .impIntro (.impIntro (lookupStored (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  exact HistoryRow.apply (Row.history (law.run ok v.up G) _) (r.history _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields