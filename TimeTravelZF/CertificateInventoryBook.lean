import TimeTravelZF.CertificateInventoryTrialResult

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




open AnswerCode.Route.Service (Site)

open AnswerCode.Route.Service.Site (Supply)


open AnswerCode.Route.Service (chargeLaw needed values body packedFrame ρ)
open AnswerCode.Route.Service.Site (Address)


open AnswerCode.Route.Service.Site



open Template.Standard (Admissible)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service (relocate)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)

open Admission.Verify.Issue.Journal.Return (Blueprint)
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site.Trip.Issued

set_option maxHeartbeats 850000

open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
set_option maxHeartbeats 250000
set_option pp.maxSteps 310

open Template.Bundle (Family shifting oneDown)
open Template.Bundle.Family (Relocated)
open AnswerCode.Route.Service (good subExpr)
open JournalExtension (book)
open Admission.Verify.Issue.Journal (answerTable)

def logFamily := Family.records (z.priorClosed k) answerClosed

def logAt (s : Slot 2) (τ : Pattern.Slots 2 m) (log : Term m) :=
  (z.logFamily k).code (s.plug τ (fun _ : Fin 1 => log))

def memberRead (s : Slot 2) (τ : Pattern.Slots 2 m) (log : Term m)
    (cap : formulaPeak presence < s.arity) :
    Proof hypotheses (.eq
      (s.form (extend τ) (mem (rise log) (.var 0)))
      (Pattern.form (extend (s.plug τ (fun _ : Fin 1 => log))) (mem (.var 1) (.var 0)))) := by
  let f : Fin 1 → Term m := fun _ => log
  let A := mem (.var (n := 2) 1) (.var 0)
  have bound : formulaPeak A < s.arity := cap
  let e := s.staticForm (Δ := hypotheses) (extend (s.plug τ f)) A bound
  have eq : s.form (extend (s.plug τ f)) A = s.form (extend τ) (mem (rise log) (.var 0)) := by
    rw [s.plugUp,s.plugForm]
    simp only [A,mem,Formula.subst,Term.subst_binary,Term.subst_one]
    rfl
  rw [eq] at e
  exact e.symmEq

def bookAcross {w : Term 2} (s : Slot 2) (ok : s.Good hypotheses)
    (τ : Pattern.Slots 2 m) (v : Admissible localInputs (Pattern.replace ρ τ) w)
    (log : Term m) {guard : Term 2} (valid : ∀ u, Proof localInputs (well (.unary .succ u) guard))
    (eq : (z.priorTest k).subst ρ = guard) :
    Proof localInputs (.eq (previous (z.logAt k s τ log))
      (book ((relocate s).expr (twice (Pattern.replace ρ τ) 0) log) guard answerTable)) := by
  let A := Family.records valid (fun u => AnswerCode.answerSafe ClaimCode.safe u AnswerCode.Route.Service.source)
  have rel : Relocated (z.logFamily k) A := by
    unfold logFamily A Family.records
    apply Relocated.fixed (Relocated.ordinary _)
    simp only [arrow,Pattern.substCons,Pattern.substNum,eq,Term.subst_unary]
    rfl
  let f : Fin 1 → Term m := fun _ => log
  let ξ := (relocate s).plug (Pattern.replace ρ τ) f
  have rename : Pattern.replace ρ (s.plug τ f) = ξ := by
    funext d i
    exact subExpr s (τ d) (f i)
  let a := ((relocate s).plugOk (good ok) v f).stable
  let b := oneDown a
  let c := oneDown b
  let first := A.move (shifting a b (fun i =>
    (Action.shiftTerm _ _).eqTrans (a.shift 0 0 (by decide) i)))
  let second := A.move (shifting b c (fun i =>
    (Action.shiftTerm _ _).eqTrans (b.shift 0 0 (by decide) i)))
  unfold previous logAt
  rw [rel _,rename]
  exact (mapTwo Shift.form first (.refl _)).eqTrans
    (second.eqTrans (Family.recordsAt valid
      (fun u => AnswerCode.answerSafe ClaimCode.safe u AnswerCode.Route.Service.source) c))


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields