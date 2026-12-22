import TimeTravelZF.CertificateSessionModeBranches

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




open Dynamic.Session.CommandProof (Actions Branches route)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit

open Admission.Verify.Issue.Journal.Return.Blueprint (selected channels)

def modePorts (k : Nat) (P : Ports) : Ports :=
  { P with minimumArity := max P.minimumArity (formulaPeak (FifthMode.law k Term.var) + 1) }

theorem modeRoom :
    let Q := modePorts k P
    formulaPeak (FifthMode.law k Term.var) < ((selected k z Q).frame k (channels k Q)).arity := by
  have q := Nat.le_max_right P.minimumArity (formulaPeak (FifthMode.law k Term.var) + 1)
  have c := Nat.le_trans q (Nat.le_max_left _ (responseCapacity k).width)
  have a := Nat.le_trans c (Nat.le_max_left _ (formulaPeak (catalogLaw k) + 1))
  have b := Nat.le_trans a (Nat.le_max_left _ (screenCapacity k).width)
  have d := Nat.le_trans b (Nat.le_max_left _ (Dynamic.Session.sessionCapacity k).width)
  exact Nat.le_trans d (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))

def nineModeProof (r : Actions)
    (branches :
      let Q := modePorts k P
      let s := selected k z Q
      let c := channels k Q
      let D := s.screenedService k c rest fallback (route r)
      Branches (s.frame k c) D r (.var (n := 33) 2) (.var 1) (.var 0)) :
    let Q := modePorts k P
    let s := selected k z Q
    let c := channels k Q
    let D := s.screenedService k c rest fallback (route r)
    Dynamic.Session.CommandProof.checked D (s.frame k c) 30 := by
  let Q := modePorts k P
  let s := selected k z Q
  let c := channels k Q
  let D := s.screenedService k c rest fallback (route r)
  have gt := (s.sessionRoom k (reserveScreen (receiverPorts k (responsePorts k Q)) k)).sets.wide
  exact Dynamic.Session.CommandProof.compile (D := D) (r := r) gt rfl
    (Dynamic.Session.CommandProof.combine (D := D) (raw := s.rawAt k c) gt
      (z.modeRoom k P) rfl branches)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields