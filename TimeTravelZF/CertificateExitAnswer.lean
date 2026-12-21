import TimeTravelZF.CertificateExitArchive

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

def numberCost (t : Term 30) :=
  match Inaccessible.Induction.Provenance.funded (.zero 1) t with
  | .imp _ result => result
  | _ => .falsum

def exitAnswer :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    let t := w.exitAddress k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0)
      (w.atNumber k R.guarded t) := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let G := w.numberScope k R rest fallback cmd orig
  let t := w.exitAddress k R rest fallback cmd orig
  have read := z.exitAccess k P rest fallback cmd orig
  have file := (w.exitFiles k R rest fallback cmd orig).1
  have rule := w.numberLookup k R t (G.valid 0) file
  exact HistoryRow.apply (HistoryRow.apply (rule.history _) (read.1.history _)) (read.2.history _)

def exitCredit :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    let t := w.exitAddress k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0)
      ((w.frame k R.guarded).form (w.liftedSlots k) (numberCost t)) := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let G := w.numberScope k R rest fallback cmd orig
  let t := w.exitAddress k R rest fallback cmd orig
  have read := z.exitAccess k P rest fallback cmd orig
  have file := (w.exitFiles k R rest fallback cmd orig).2
  have rule := w.numberPayment k R t G file
  exact HistoryRow.apply (HistoryRow.apply rule (read.1.history _)) (read.2.history _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields