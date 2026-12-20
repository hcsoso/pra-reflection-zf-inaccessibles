import TimeTravelZF.CertificateChannelAgreement

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter.Slot (Ports termPeak peak)
open Parameter.Slot.compiled (SiteRoom getItem getInput siteIndex siteInput)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k d : Nat) (P : Ports)

def requiredWidth :=
  1 + max (max (peak getItem) (peak getInput))
    (max (max (peak FamilyCode.firstTest) (peak FamilyCode.secondTest))
      (max (termPeak (siteIndex (.var (n := 29) 10)))
        (termPeak (siteInput (.var (n := 29) 10)))))

theorem roomForSites (h : requiredWidth ≤ d) : SiteRoom ((z.bind k P).slots k d) := by
  have gt := ((z.bind k P).room k d).wide
  have le : d ≤ ((z.bind k P).slots k d).arity := Nat.le_max_right _ _
  unfold requiredWidth at h
  exact ⟨⟨gt,by omega,by omega⟩,by omega,by omega⟩

def siteAgreement (h : requiredWidth ≤ d) :
    let Q := z.bind k P
    Proof hypotheses (.eq (z.siteCode k z.admission)
      ((Q.slots k d).form (Layout.slotsFor k z.input) (oldSites (Q.siteChannel k d) (.var 10)))) := by
  let Q := z.bind k P
  have le : d ≤ (Q.slots k d).arity := Nat.le_max_right _ _
  have room := z.roomForSites k d P h
  unfold requiredWidth at h
  have r : Parameter.Slot.compiled (Q.slots k d) hypotheses (RootCode.gate z.admission)
      (Q.siteChannel k d) := by
    unfold Parameter.Slot.compiled
    rw [Ports.siteCode]
    exact .refl _
  exact Parameter.Slot.compiled.sites room (Layout.slotsFor k z.input) r (.var 10)
    (by change _ < (Q.slots k d).arity; omega) (by change _ < (Q.slots k d).arity; omega)

def compiledSites (h : requiredWidth ≤ d) :
    let Q := z.bind k P
    (z.retained k).Fact k ((Q.slots k d).form (Layout.slotsFor k z.input)
      (oldSites (Q.siteChannel k d) (.var 10))) :=
  (z.extraProof k z.admission).cast (z.siteAgreement k d P h)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
