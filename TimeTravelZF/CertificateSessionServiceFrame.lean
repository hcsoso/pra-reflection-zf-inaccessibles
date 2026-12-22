import TimeTravelZF.CertificateSessionWidthServices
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




open Dynamic.Session.CommandProof (Actions FixedBranches route)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit

open Admission.Verify.Issue.Journal.Return.Blueprint (selected channels)


open Dynamic.Session (serviceWidth controllerSend controllerReply fixedAtWidth)

/-- Reserve the space used by all fixed controller proofs before choosing
    the scanner and the minimum test. Neither choice decreases this bound. -/
def servicePorts (k : Nat) (P : Ports) : Ports :=
  { P with minimumArity := max P.minimumArity (serviceWidth k) }

theorem serviceRoom (h : serviceWidth k ≤ P.minimumArity) :
    let Q := modePorts k P
    serviceWidth k ≤ ((selected k z Q).frame k (channels k Q)).arity := by
  have q := Nat.le_trans h (Nat.le_max_left _ (formulaPeak (FifthMode.law k Term.var) + 1))
  have c := Nat.le_trans q (Nat.le_max_left _ (responseCapacity k).width)
  have a := Nat.le_trans c (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have b := Nat.le_trans a (Nat.le_max_left _ (screenCapacity k).width)
  have d := Nat.le_trans b (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact Nat.le_trans d (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

/-- The program for a branch reads the policy and the fuel channel.
    These are already determined before the action table is installed. -/
def serviceActions (selector : Program 3) (minimum : Program 2) : Actions :=
  let Q := modePorts k P
  let s := selected k z Q
  let ch := channels k Q
  let D := s.screenedService k ch (controllerSend k selector rest)
    (controllerReply k selector fallback) (.zero 2)
  D.services minimum D.fifthMachine

def checkedFixed (h : serviceWidth k ≤ P.minimumArity) (selector : Program 3) (minimum : Program 2) :
    let Q := modePorts k P
    let s := selected k z Q
    let ch := channels k Q
    let r := z.serviceActions k P rest fallback selector minimum
    let D := s.screenedService k ch (controllerSend k selector rest)
      (controllerReply k selector fallback) (route r)
    FixedBranches (s.frame k ch) D r (.var (n := 33) 2) (.var 1) (.var 0) := by
  let Q := modePorts k P
  let s := selected k z Q
  let ch := channels k Q
  let send := controllerSend k selector rest
  let reply := controllerReply k selector fallback
  let r := z.serviceActions k P rest fallback selector minimum
  let D := s.screenedService k ch send reply (route r)
  exact fixedAtWidth (D := D) (slot := s.frame k ch) (minimum := minimum)
    (raw := s.rawAt k ch) (admission := s.siteAtFrame k ch)
    (z.serviceRoom k P h) rfl (Dynamic.Session.PriceFloor.screened s k ch send reply (route r))
    selector rest fallback rfl rfl

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
