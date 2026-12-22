import TimeTravelZF.CertificateRelocateAccess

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
set_option maxHeartbeats 450000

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

variable (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)




open AnswerCode.Route.Service (Site)

open AnswerCode.Route.Service.Site (Supply)


open AnswerCode.Route.Service (chargeLaw needed values body packedFrame ρ)
open AnswerCode.Route.Service.Site (Address)


open AnswerCode.Route.Service.Site



open Template.Standard (Admissible)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (relocate)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)

def certificateFormula :=
  Slot.resultAt (z.screenedService k P.guarded rest fallback cmd)
    (.var 20) (.var 17) baseState.log (requestData orig) (.var 27)
    (requestState orig) baseState.current

def certificateSupply : Supply (z.exitLayout k P rest fallback cmd orig) := by
  let w := z.catalogFields k P
  let R := fullPorts k P
  let Q := R.guarded
  let D := w.screenedService k Q rest fallback cmd
  let u := w.savedFields k Q
  let s := w.frame k Q
  let ok := w.guardedFrame k R
  let v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  let A := w.certificateFormula k R rest fallback cmd orig
  let good := s.formulaOk ok v.up A
  let x := Restart.payload (.var 20) baseState.current (.var 17)
    (TreeScan.Travel.pair baseState.log (requestData orig))
  let H := s.trialScope D ok v (u.opened k) (Slot.trialReady D (.var 20) (.var 17) baseState.current)
    x (.var 27) (requestState orig)
  let row : Row hypotheses (.unary .succ (inner width)) (cons (s.form (w.liftedSlots k) A)
      (H.tail 0)) (s.form (w.liftedSlots k) A) :=
    ⟨_,Assembly.premise (H.valid 0) good⟩
  exact ⟨_,good,row.history (language k)⟩

def exitSlots := twice (Pattern.replace ρ (z.liftedSlots k))
def screenSlots := twice (Pattern.replace ρ (Layout.slotsFor k z.input))

def exitFrameOk :
    let w := z.catalogFields k P
    Admissible localInputs (Pattern.replace ρ (w.liftedSlots k))
      (W (z.exitLayout k P rest fallback cmd orig)) := by
  intro w
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  rw [liftedSlots,Pattern.substExtend]
  exact v.up

def screenFrameOk :
    let w := z.catalogFields k P
    Admissible localInputs (Pattern.replace ρ (Layout.slotsFor k w.input))
      (W (z.screenLayout k P)) := by
  intro w
  have v := packedFrame k width w.symbol
  rw [← subInner] at v
  exact v

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields