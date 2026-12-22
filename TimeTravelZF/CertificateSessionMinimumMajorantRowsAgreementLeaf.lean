import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementAtoms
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

open Arithmetic.Certificate (program)
open Arithmetic.Certificate.GateCode (Generates)
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Script.Scan


namespace AgreementCost
open TreeScan.Library.Partial.Walk (entry run)
open TreeScan.Library.Partial


open Arithmetic.Certificate.Majorant.NegLift (Syntax Plan)


attribute [local irreducible] Arithmetic.Certificate.term
variable {p : Aux.F → Position n} {f : Aux.F → Aux.F} {src : Bool}
variable {w x : Aux.F → Term n}
theorem atomRuleBound (src : Bool) (j : Nat) (hj : j < 5) {a r u d v : Aux.F → Term n}
    (ha : Small a) (hr : Small r) (hu : Small u) (hd : Small d) (hv : Small v) :
    Der (fun A => (go src (tagTerm j (a A)) (tagTerm j .zero) (r A) (u A) (d A) (v A))) := by
  let σ : Aux.F → Fin 5 → Term n := fun A => (Fin.cases (a A) (Fin.cases (r A) (Fin.cases (u A) (Fin.cases (d A) (Fin.cases (v A) Fin.elim0)))))
  have p := Der.fixed (σ := σ) (atomRule src j hj (.var (n := 5) 0) (.var (n := 5) 1) (.var (n := 5) 2) (.var (n := 5) 3) (.var (n := 5) 4))
    (Fin.cases ha (Fin.cases hr (Fin.cases hu (Fin.cases hd (Fin.cases hv (fun j => Fin.elim0 j))))))
  simpa only [go,permit,Internal.lower,tagTerm,joinCode,Rename.depth,Rename.key,Library.Partial.Walk.entry,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,targetAt,Fin.cases_zero,Fin.cases_succ] using! p

theorem rowCloseBound  {a b r u d v : Aux.F → Term n}
    (ha : Small a) (hb : Small b) (hr : Small r) (hu : Small u) (hd : Small d) (hv : Small v) :
    Der (fun A => (go true (joinCode 5 (a A) (b A)) (tagTerm 5 (targetAt true (a A) (d A) (v A))) (r A) (u A) (d A) (v A))) := by
  let σ : Aux.F → Fin 6 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (r A) (Fin.cases (u A) (Fin.cases (d A) (Fin.cases (v A) Fin.elim0))))))
  have p := Der.fixed (σ := σ) (rowClose  (.var (n := 6) 0) (.var (n := 6) 1) (.var (n := 6) 2) (.var (n := 6) 3) (.var (n := 6) 4) (.var (n := 6) 5))
    (Fin.cases ha (Fin.cases hb (Fin.cases hr (Fin.cases hu (Fin.cases hd (Fin.cases hv (fun j => Fin.elim0 j)))))))
  simpa only [go,permit,Internal.lower,tagTerm,joinCode,Rename.depth,Rename.key,Library.Partial.Walk.entry,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,targetAt,Fin.cases_zero,Fin.cases_succ] using! p

theorem rowOpenBound  {a b r u d v : Aux.F → Term n}
    (ha : Small a) (hb : Small b) (hr : Small r) (hu : Small u) (hd : Small d) (hv : Small v) :
    Der (fun A => (.imp (.eq (targetAt false (a A) (d A) (v A)) (b A)) (go false (tagTerm 5 (a A)) (tagTerm 5 (b A)) (r A) (u A) (d A) (v A)))) := by
  let σ : Aux.F → Fin 6 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (r A) (Fin.cases (u A) (Fin.cases (d A) (Fin.cases (v A) Fin.elim0))))))
  have p := Der.fixed (σ := σ) (rowOpen  (.var (n := 6) 0) (.var (n := 6) 1) (.var (n := 6) 2) (.var (n := 6) 3) (.var (n := 6) 4) (.var (n := 6) 5))
    (Fin.cases ha (Fin.cases hb (Fin.cases hr (Fin.cases hu (Fin.cases hd (Fin.cases hv (fun j => Fin.elim0 j)))))))
  simpa only [go,permit,Internal.lower,tagTerm,joinCode,Rename.depth,Rename.key,Library.Partial.Walk.entry,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,targetAt,Fin.cases_zero,Fin.cases_succ] using! p

theorem pairRuleBound (src : Bool) (j : Nat) (hj : j = 6 ∨ j = 7) {a b c e r u d v : Aux.F → Term n}
    (ha : Small a) (hb : Small b) (hc : Small c) (he : Small e) (hr : Small r) (hu : Small u) (hd : Small d) (hv : Small v) :
    Der (fun A => (.imp (.eq (targetAt src (a A) (d A) (v A)) (c A)) (.imp (.eq (targetAt src (b A) (d A) (v A)) (e A))
      (go src (joinCode j (a A) (b A)) (joinCode j (c A) (e A)) (r A) (u A) (d A) (v A))))) := by
  let σ : Aux.F → Fin 8 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (c A) (Fin.cases (e A) (Fin.cases (r A) (Fin.cases (u A) (Fin.cases (d A) (Fin.cases (v A) Fin.elim0))))))))
  have p := Der.fixed (σ := σ) (pairRule src j hj (.var (n := 8) 0) (.var (n := 8) 1) (.var (n := 8) 2) (.var (n := 8) 3) (.var (n := 8) 4) (.var (n := 8) 5) (.var (n := 8) 6) (.var (n := 8) 7))
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases he (Fin.cases hr (Fin.cases hu (Fin.cases hd (Fin.cases hv (fun j => Fin.elim0 j)))))))))
  simpa only [go,permit,Internal.lower,tagTerm,joinCode,Rename.depth,Rename.key,Library.Partial.Walk.entry,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,targetAt,Fin.cases_zero,Fin.cases_succ] using! p


end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
