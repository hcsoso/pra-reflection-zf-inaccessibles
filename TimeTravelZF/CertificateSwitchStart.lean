import TimeTravelZF.CertificateSwitchCode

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
open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Template (HistoryRow)
open ScannerCode (fixedP)
open Slot.compiled (three fixed)

def inspectAgreement (t : Term m) (σ : Pattern.Slots 2 m) :
    let w := z.switched k P
    let S := w.frame k P.guarded
    Proof hypotheses (.eq (S.form σ (prior (w.ordinaryAtFrame k P.guarded) t))
      (S.form σ (prior (Mode.choose k (w.rawAt k P.guarded)) t))) := by
  let w := z.switched k P
  have room := w.roomForSites k (frameWidth k) P.guarded
    (Nat.le_trans (fitsController k) (frameController k))
  have a := Slot.compiled.inspectSite room (z.protectedAgreement k P)
  have b := Slot.compiled.inspectSite room (w.switchedAgreement k P.guarded)
  have head := Proof.eqTrans (Proof.symmEq a) b
  exact Template.pairMove 1 (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode head (.refl _)))) (.refl _)

def startOnOrdinary (rest fallback : Program 3) (orig : Term 29) :
    let w := z.switched k P
    w.conclusionAt k P.guarded (.imp (prior (w.ordinaryAtFrame k P.guarded) receiverAddress)
      (w.initialReturn k P.guarded rest fallback orig)) := by
  let w := z.switched k P
  have row := w.selectedStart k P (w.rawAt k P.guarded) rest fallback orig
  have e := z.inspectAgreement k P receiverAddress (Layout.slotsFor k w.input)
  exact HistoryRow.cast row (Template.pairMove 3 e.symmEq (.refl _))

def ordinarySplit (rest fallback : Program 3) (orig : Term 29) :
    let w := z.switched k P
    let A := prior (w.ordinaryAtFrame k P.guarded) receiverAddress
    let B := w.initialReturn k P.guarded rest fallback orig
    w.conclusionAt k P.guarded (.imp B.neg A.neg) := by
  let w := z.switched k P
  let A := prior (w.ordinaryAtFrame k P.guarded) receiverAddress
  let B := w.initialReturn k P.guarded rest fallback orig
  have r : w.conclusionAt k P.guarded (.imp (.imp A B) (.imp B.neg A.neg)) :=
    w.runFrame k P (.impIntro (.impIntro (.impIntro
      (.impElim (.logical (.premise (.succ .zero))) (.impElim
        (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero)))))))
  exact HistoryRow.apply r (z.startOnOrdinary k P rest fallback orig)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
