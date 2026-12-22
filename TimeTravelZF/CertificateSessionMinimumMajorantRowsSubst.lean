import TimeTravelZF.CertificateSessionMinimumMajorantRowsPrice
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

namespace LiftRows
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Replay.SetReply.Ticket.MobilePair
open Vault.Lower Path.Retain
open Arithmetic.Certificate (term)
attribute [local irreducible] Arithmetic.Certificate.term



variable {m : Nat}

def Frame.sub (w : Frame m) (σ : Fin m → Term n) : Frame n :=
  ⟨w.y.subst σ,w.v.subst σ,w.x.subst σ,w.c.subst σ,w.N.subst σ,w.p.subst σ,w.s.subst σ,w.log.subst σ,w.labels.subst σ,w.tape.subst σ,w.bound.subst σ⟩

set_option linter.unusedSimpArgs false
theorem claimSub (G : TagReturn.Guard) (k : Nat) (ρ : Program 2) (w : Frame m)
    (s d t : Term m) (σ : Fin m → Term n) :
    (claim G k ρ w s d t).subst σ = claim G k ρ (w.sub σ) (s.subst σ) (d.subst σ) (t.subst σ) := by
  (subst_formulas claim Check.Cells.tree Parametric.valid MobilePair.Tree.ok Frame.sub)
  all_goals simp only [Frame.sub,History.numberSubst,Travel.pair,TreeScan.push,Travel.size,
    fst,snd,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

theorem buildSub (w : Frame m) (d a b : Term m) (σ : Fin m → Term n) :
    (build w d a b).subst σ = build (w.sub σ) (d.subst σ) (a.subst σ) (b.subst σ) := by
  simp only [build,Cert.header,Cert.pointer,Cert.details,hd,tl,TreeScan.node,TreeScan.push,Travel.pair,Frame.sub,
    hd,tl,fst,snd,Term.subst_unary,Term.subst_binary,Term.subst]

theorem leftSub (w : Frame m) (σ : Fin m → Term n) : w.l.sub σ = (w.sub σ).l := by
  simp only [Frame.sub,Frame.l,lhs,hd,tl,fst,snd,Term.subst_unary,Term.subst]

theorem rightSub (w : Frame m) (σ : Fin m → Term n) : w.r.sub σ = (w.sub σ).r := by
  simp only [Frame.sub,Frame.r,rhs,hd,tl,fst,snd,Term.subst_unary,Term.subst]

theorem bindSub (w : Frame m) (σ : Fin m → Term n) (b : Bool) : (w.bind b).sub σ = (w.sub σ).bind b := by
  simp only [Frame.sub,Frame.bind,Env.extended,lhs,rhs,hd,tl,fst,snd,Term.subst_unary,Term.subst_binary,Term.subst]

end LiftRows

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
