import TimeTravelZF.CertificateSessionMinimumSeedStep
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports)
open Template (HistoryRow)
open FamilyCode (inner)
open Inaccessible.Induction (language)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open Dynamic.Session.CommandProof (Actions FixedBranches route)
variable (z : Fields) (k : Nat) (P : Ports) (rest fallback : Program 3) (orig : Term 29)
set_option maxHeartbeats 750000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Dynamic.Session (controllerSend controllerReply serviceWidth)


open Pattern (Slots)
open Template.Standard (Admissible)
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Slot.Launch (Symbols)
open LaunchLog (seedStack)
set_option maxRecDepth 9000

variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)



open Dynamic.Session
open Dynamic.Session.Seed (ordinary routeSchema)

namespace SeedInput



open Template.Bundle (Family front shifted)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock)
variable {n : Nat} {S : Slot 2} {Δ : List (Formula 2)} {w : Term 2} {τ : Slots 2 n}


def output (D : Dynamic.Session) (a : SeedArgs) :=
  let x := rise a.input
  let t := Term.var (n := 30) 0
  successor D (rise a.p) x t (Frozen.pairState (D.row x t) t).receiverTree

end SeedInput

open Template.Bundle (Family)

def newTape :=
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  (z.seedFrame k P T).expr (extend σ 0) (SeedInput.output D a)

def newTapeOk (v : Admissible hypotheses σ width) :
    Proof hypotheses (expression (.unary .succ width) (z.newTape k P rest fallback T a σ)) :=
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  (z.seedFrame k P T).exprOk (w.guardedFrame k (fullPorts k Q)) _ (v.up.valid 0) _

def newEdge (v : Admissible hypotheses σ width) (gt : 3 < (z.seedFrame k P T).arity)
    (align : Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) (rise a.src.tape))
      (z.firstVector k P T 0))) :
    z.answerRow k P rest fallback T a σ
      ((Family.plain (Δ := hypotheses) (Family.transition k)).atArgs
        (Template.Bundle.front (z.newTape k P rest fallback T a σ) (z.firstVector k P T))) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let x := rise a.input
  let t := Term.var (n := 30) 0
  let c := (Frozen.pairState (D.row x t) t).receiverTree
  let G := ((z.seedFields k P T).launching k).up
  let r := SeedInput.successorRow D (rise a.p) (rise a.base) x (rise a.table) t
    (rise a.src.tape) c gt (w.guardedFrame k (fullPorts k Q)) v.up G (z.firstVector k P T) align
  exact r.history (language k)

def firstAlignment (τ : Slots 2 6) (D : Dynamic.Session) :
    Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend (z.launchSlots k τ) 0)
      (rise (SeedInput.args D).src.tape)) (z.firstVector k P T 0)) :=
  SeedInput.alignment (z.startValid k) 0

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
