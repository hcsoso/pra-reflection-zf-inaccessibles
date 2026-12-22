import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumClose
import TimeTravelZF.CertificateSessionMinimumMajorantRowsShiftSize
import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularTogether

import TimeTravelZF.CertificateSessionMinimumMajorantRowsReadCongr
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

namespace AgreementCost

open TreeScan.Library TreeScan.Library.Partial
open Source.Quote (form num lit mk)
open Library.Encode (val)
open Arithmetic.Certificate.Majorant (left right)
open Arithmetic.Certificate (term)


open Script.Scan Lowering
open Rename


attribute [local irreducible] Arithmetic.Certificate.term
variable {a b : Aux.F → E n}


theorem shifting (n : Nat) : Shifting n := by
  intro d x w t hd hx hw ht
  let ns A := Env.nums (Env.extended true (w A) (x A))
  let ms A := Env.nums (w A)
  have hns : Small ns := un .rightCode (un Aux.Replay.Numeric.bindings (bin _ hw hx))
  have hms : Small ms := un .rightCode (un Aux.Replay.Numeric.bindings hw)
  have l := closeEqBound hd hns (shiftSize (d := d) ht)
  have r := closeEqBound hd hms ht
  have mid := readCongrBound (ν := fun A i => Partial.read (atDepth (d A) (ns A)) (shiftAt (d A) i))
    (μ := fun A => atDepth (d A) (ms A)) ht (by
      intro z hz i hi
      exact shiftSlot (d := fun A => d (z A)) (x := fun A => x (z A)) (w := fun A => w (z A))
        (pull hd hz) (pull hx hz) (pull hw hz) hi)
  simp only [Partial.readSub,Function.comp_def] at l
  exact l.trans (mid.trans r.symm)

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
