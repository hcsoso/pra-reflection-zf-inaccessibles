import TimeTravelZF.CertificateRouteFinish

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



open AnswerCode.Route.Compiler (Layout.finish)

def exitLayout : AnswerCode.Route.Compiler.Layout :=
  let R := fullPorts k P
  let w := z.catalogFields k P
  let G := w.numberScope k R rest fallback cmd orig
  let t := w.exitAddress k R rest fallback cmd orig
  ⟨language k,true,inner width,G.tail 0,w.liftedTerm k R.guarded t⟩

def exitCompiled (r : (z.exitLayout k P rest fallback cmd orig).localRow) :
    let R := fullPorts k P
    let w := z.catalogFields k P
    let G := w.numberScope k R rest fallback cmd orig
    HistoryRow (language k) hypotheses (.unary .succ (inner width)) (G.tail 0) bottom := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let G := w.numberScope k R rest fallback cmd orig
  let t := w.exitAddress k R rest fallback cmd orig
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have arg := (w.frame k R.guarded).exprOk (w.guardedFrame k R) _ (v.up.valid 0) t
  exact (z.exitLayout k P rest fallback cmd orig).finish r (G.valid 0) arg
    (.logical (.premise .zero)) (z.exitAnswer k P rest fallback cmd orig)

def screenLayout : AnswerCode.Route.Compiler.Layout :=
  let w := z.catalogFields k P
  let Q := (fullPorts k P).guarded
  let u := (w.withJournal k Q).screenedJournal k Q
  ⟨language k,false,inner width,(u.opened k).tail 0,w.receiverTerm k Q⟩

def screenCompiled (r : (z.screenLayout k P).localRow)
    (proofs : (z.catalogFields k P).screenCases k (fullPorts k P) rest fallback cmd orig) :
    let w := z.catalogFields k P
    let Q := (fullPorts k P).guarded
    let u := (w.withJournal k Q).screenedJournal k Q
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom := by
  let R := fullPorts k P
  let w := z.catalogFields k P
  let u := (w.withJournal k R.guarded).screenedJournal k R.guarded
  have v := Template.Root.fields (Δ₂ := hypotheses) k width w.symbol
  have arg := (w.frame k R.guarded).exprOk (w.guardedFrame k R) _ (v.valid 0) receiverAddress
  exact (z.screenLayout k P).finish r ((u.opened k).valid 0) arg
    (.logical (.premise .zero)) (z.screenAnswer k P rest fallback cmd orig proofs)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields