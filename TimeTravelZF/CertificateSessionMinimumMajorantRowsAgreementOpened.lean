import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementOpen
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
theorem stripRuleBound  {a b : Aux.F → Term n}
    (ha : Small a) (hb : Small b) :
    Der (fun A => (.imp (.eq (a A) (tagTerm 11 (b A))) (.eq (tl (a A)) (b A)))) := by
  let σ : Aux.F → Fin 2 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) Fin.elim0))
  have p := Der.fixed (σ := σ) (stripRule  (.var (n := 2) 0) (.var (n := 2) 1))
    (Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j)))
  simpa only [go,permit,Internal.lower,tagTerm,joinCode,Rename.depth,Rename.key,Library.Partial.Walk.entry,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,tl,Fin.cases_zero,Fin.cases_succ] using! p


theorem tailOf {a b : Aux.F → Term n} (e : Equal a (fun A => tagTerm 11 (b A))) :
    Equal (fun A => tl (a A)) b :=
  let h := SignatureCost.sm e.dst
  ⟨un .rightCode (un .pred e.src),h,useLaw (stripRuleBound e.src h) e.cert⟩

theorem bodyCost (hf : Syntax f) (hw : Small w) :
    Equal (fun A => tl (Library.Partial.Walk.code (w A) (tagTerm 11 (val (form (f A))))))
      (fun A => Library.Partial.label (w A) 1 (f A)) := by
  have hu : Syntax (fun A => .exN (f A)) := (Below.constant 11).join hf
  have eq := (readTag 11 (readVal (n := n) (codePrice hf))).out
  have hn := un .rightCode (un Aux.Replay.Numeric.bindings hw)
  exact tailOf ((Equal.binary (Library.Partial.Walk.run true) eq.symm (.refl hn)).trans
    (codeEq hu hw))

theorem openedBound (op : Opening n) (hf : Syntax f) (hw : Small w) (hx : Small x) :
    Equal (fun A => Library.Partial.Walk.opened
      (tl (Library.Partial.Walk.code (w A) (tagTerm 11 (val (form (f A)))))) (x A))
      (fun A => Library.Partial.Walk.code (Env.extended true (w A) (x A)) (val (form (f A)))) := by
  have q := bodyCost hf hw
  have h := openRun (openLeaves op) hf hw hx q.dst
  have env : Small (fun A => Env.extended true (w A) (x A)) := bin _ hw hx
  exact (Equal.binary (Library.Partial.Walk.run false) q (.refl hx)).trans
    (h.trans (codeEq hf env).symm)

end AgreementCost
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
