import TimeTravelZF.CertificateRouteSelector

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

variable (rest fallback : Program 3) (cmd : Program 2) (orig : Term 29)




open AnswerCode.Route.Service (Site)

def exitSite : Site (z.exitLayout k P rest fallback cmd orig) := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let G := w.numberScope k R rest fallback cmd orig
  let t := w.exitAddress k R rest fallback cmd orig
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have arg := (w.frame k R.guarded).exprOk (w.guardedFrame k R) _ (v.up.valid 0) t
  exact ⟨G,rfl,arg⟩

def screenSite : Site (z.screenLayout k P) := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have arg := (w.frame k R.guarded).exprOk (w.guardedFrame k R) _ (v.valid 0) receiverAddress
  exact ⟨u.opened k,rfl,arg⟩

def exitFromEvidence (h : (z.exitSite k P rest fallback cmd orig).result) :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0) bottom :=
  (z.exitSite k P rest fallback cmd orig).finish h (z.exitAnswer k P rest fallback cmd orig)

def screenFromEvidence (h : (z.screenSite k P).result)
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let u := (w.withJournal k Q).screenedJournal k Q
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom :=
  (z.screenSite k P).finish h (z.screenAnswer k P rest fallback cmd orig proofs)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields