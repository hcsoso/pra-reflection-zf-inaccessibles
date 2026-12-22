import TimeTravelZF.CertificateScanTableLookup

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Provenance
open Inaccessible.Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ControllerSite.At)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Replay.headPair Replay.inputs Replay.data)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer renaming ruleAt → atRule
namespace FixedLookup
variable {u : Term n}
variable {m : Nat}

theorem subjectSub (σ : Fin n → Term m) (u : Term n) :
    (Read.subject u).subst σ = Read.subject (u.subst σ) := by
  simp only [Read.subject,Replay.headPair,fst,snd,Term.subst_unary]

theorem contextSub (σ : Fin n → Term m) (u : Term n) :
    (Read.context u).subst σ = Read.context (u.subst σ) := by
  simp only [Read.context,Replay.inputs,Replay.data,fst,snd,Term.subst_unary]

theorem absentSub (σ : Fin n → Term m) (u : Term n) (es : List Index.Key) :
    (absent u es).subst σ = absent (u.subst σ) es := by
  induction es with
  | nil => simp only [absent,Formula.subst,Term.subst_zero]
  | cons e es ih =>
    simp only [absent,Formula.subst,Formula.neg,ih,located,Volume.fromSite,code,Library.Encode.raw,val,
      TreeScan.ctx,TreeScan.fields,hd,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      subjectSub,contextSub]

theorem ruleSub (σ : Fin n → Term m) (u : Term n) (a b : Program 3) :
    (ruleAt a b u).subst σ = ruleAt a b (u.subst σ) := by
  simp only [atRule,TreeScan.enabled,branchValue,TreeScan.ctx,TreeScan.fields,hd,tl,TreeScan.lhs,
    TreeScan.rhs,Replay.headPair,Replay.inputs,Replay.data,fst,snd,Formula.subst,Term.subst_ternary,Term.subst_unary,
    Term.subst_one]

def schema (es : List Index.Key) : Formula 3 := law es (.var 0) (.var 1) (.var 2)

theorem substitute (σ : Fin 3 → Term n) (es : List Index.Key) :
    (schema es).subst σ = law es (σ 0) (σ 1) (σ 2) := by
  simp only [schema,law,excluded,Formula.neg,Formula.subst,Read.subst,ruleSub,absentSub,read,
    Dynamic.Session.UnaryRead.readAt,TreeScan.ctx,TreeScan.fields,hd,Term.subst_ternary,
    Term.subst_unary,Term.subst_one,subjectSub,contextSub,Term.subst]

def instantiate (es : List Index.Key) (subset : es ⊆ Index.entries)
    (bound : Slot.formulaPeak (schema es) < slot.arity) (u y z : Term n) :
    Procedure slot Δ (law es u y z) := by
  let σ := input u y z
  have h : Procedure slot Δ ((schema es).subst σ) := .fixed σ (proof es subset _ _ _) bound
  rw [substitute] at h
  exact h

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
