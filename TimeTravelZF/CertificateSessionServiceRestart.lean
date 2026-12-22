import TimeTravelZF.CertificateSessionServiceFrame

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
set_option maxHeartbeats 350000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued

open ScanTable (Codes)
open ScanTable.FixedLookup (reader tailRule top finalSites keysOf)
open ScanTable.FixedLookup.NumberGate (Handler)
open Slot (formulaPeak)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)
open Pattern (extend)

variable (c : Codes) (d : Nat)


open Dynamic.Session (controllerSend controllerReply serviceWidth)

def serviceRestart (selector : Program 3) (minimum : Program 2) (key : Program 2) (rows : List Key)
    (sub : keysOf finalSites ⊆ rows) (paths : Handler key)
    (done :
      let R := servicePorts k P
      let Q := routedPorts k R c d
      let r := z.serviceActions k Q rest fallback selector minimum
      z.launchWork k R (controllerSend k selector rest) (controllerReply k selector fallback)
        orig c d r key rows) :
    let Q := modePorts k (routedPorts k (servicePorts k P) c d)
    let w := selected k z Q
    let ch := channels k Q
    let u := (w.withJournal k ch).screenedJournal k ch
    HistoryRow (language k) hypotheses (inner width) ((u.opened k).tail 0) bottom := by
  let R := servicePorts k P
  let Q := routedPorts k R c d
  let r := z.serviceActions k Q rest fallback selector minimum
  have h : serviceWidth k ≤ Q.minimumArity :=
    Nat.le_trans (Nat.le_max_right P.minimumArity _) (Nat.le_max_left _ _)
  exact z.routedRestart k R (controllerSend k selector rest) (controllerReply k selector fallback)
    orig c d r key rows sub paths (z.checkedFixed k Q rest fallback h selector minimum) done

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
