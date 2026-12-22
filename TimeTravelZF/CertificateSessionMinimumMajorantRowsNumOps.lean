import TimeTravelZF.CertificateSessionMinimumMajorantRowsNumStatic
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
attribute [local irreducible] Arithmetic.Certificate.term

theorem succBound (lo hi : Program 2) {a w : Aux.F → Term n} {t : Aux.F → E n}
    (ha : Small a) (hw : Small w)
    (e : Equal (fun A => Partial.atCode lo hi (a A) (w A)) (fun A => Partial.encode (t A))) :
    Equal (fun A => Partial.atCode lo hi (tagTerm 2 (a A)) (w A))
      (fun A => Partial.encode (inc (t A))) := by
  apply eqOfDer
  apply labels t
  intro j r hr tag
  have p := restrictEq e hr
  have q := payloadSmall (t := fun A => t (r A)) p.dst tag
  have f := incFixed lo hi j (a := fun A => a (r A)) (w := fun A => w (r A))
    (pull ha hr) (pull hw hr) q
  have h := p.cert
  simp only [partEq,tag] at h
  simp only [incAtEq,tag]
  exact useLaw f h

theorem binBound (lo hi : Program 2) (m : Bool)
    {a b w : Aux.F → Term n} {t u : Aux.F → E n}
    (ha : Small a) (hb : Small b) (hw : Small w)
    (e : Equal (fun A => Partial.atCode lo hi (a A) (w A)) (fun A => Partial.encode (t A)))
    (f : Equal (fun A => Partial.atCode lo hi (b A) (w A)) (fun A => Partial.encode (u A))) :
    Equal (fun A => Partial.atCode lo hi (joinCode (Partial.key m) (a A) (b A)) (w A))
      (fun A => Partial.encode (Partial.combine m (t A) (u A))) := by
  apply eqOfDer
  apply labels t
  intro j r hr tag
  apply labels (fun A => u (r A))
  intro k s hs tag'
  let z := fun A => r (s A)
  have hz : NegLift.Syntax z := pull (f := fun A => formulaCode (r A)) hr hs
  have p := restrictEq e hz
  have q := restrictEq f hz
  have t₁ (A : Aux.F) : labelOf (t (z A)) = j := tag (s A)
  have t₂ (A : Aux.F) : labelOf (u (z A)) = k := tag' A
  have a₁ := payloadSmall (t := fun A => t (z A)) p.dst t₁
  have b₁ := payloadSmall (t := fun A => u (z A)) q.dst t₂
  have v := combineFixed lo hi m j k (a := fun A => a (z A)) (b := fun A => b (z A))
    (w := fun A => w (z A)) (pull ha hz) (pull hb hz) (pull hw hz) a₁ b₁
  have x := p.cert
  have y := q.cert
  simp only [partEq,t₁] at x
  simp only [partEq,t₂] at y
  simp only [combineAtEq,tag,tag']
  exact useLaw (useLaw v x) y

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
