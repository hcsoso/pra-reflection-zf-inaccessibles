import TimeTravelZF.CertificateSessionMinimumSeedAccess
import TimeTravelZF.CertificateSessionMinimumSeedRecordLedger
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
set_option maxHeartbeats 750000

open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued



open Pattern (extend)
open Dynamic.Session.CommandProof (minimumLaw)
open Slot.Launch (combined symbols)
variable (scan code : Term 2)
set_option pp.maxSteps 150

open Dynamic.Session (controllerSend controllerReply serviceWidth)


open Pattern (Slots)
open Template.Standard (Admissible)
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Slot.Launch (Symbols)
open LaunchLog (seedStack)
set_option maxRecDepth 9000

variable (T : Symbols) (r : Actions) (a : SeedArgs) (σ : Slots 2 29)




open AnswerCode.Route.Service (Site ρ relocate)
open AnswerCode.Route.Service.Site (Supply)
open AnswerCode.Route.Compiler.Layout (localInputs)
open AnswerCode.Route.Service.Site.Trip (twice twiceOk across)
open Admission.Verify.Ceiling (HeaderBound)
open Template.Bundle.Destination (headerOk)
variable (v : Admissible hypotheses σ width)


open TreeScan.Travel (mem)
open Template (Row pairMove)

open Walk (Action)
open PRA.Specialize
set_option maxHeartbeats 1200000

namespace SeedBook

variable {m : Nat} {S : Slot 2} {τ : Slots 2 m} {w : Term 2}
variable (q : Program 1) (l t : Term m)

theorem hit : (mem (rise l) (.var 0)).instantiate t = mem l t := by
  simp only [mem,Formula.instantiate,Formula.subst,Term.subst_binary,Term.subst_one,
    dropRise,Term.subst,Fin.cases_zero]

theorem miss : (prior q (Term.var (n := m+1) 0)).neg.instantiate t = (prior q t).neg := by
  simp only [Inaccessible.Induction.Provenance.prior,Formula.neg,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_zero,Term.subst,Fin.cases_zero]

def body (S : Slot 2) (τ : Slots 2 m) :=
  arrow (S.form (extend τ) (mem (rise l) (.var 0)))
    (arrow (S.form (extend τ) (prior q (.var 0)).neg) answerBody)

def readBody (v : Admissible hypotheses τ w) (S : Slot 2) :
    Proof hypotheses (.eq (instanceOf (body q l S τ) (S.expr (τ 0) t))
      (arrow (S.form τ (mem l t)) (arrow (S.form τ (prior q t).neg)
        (instanceOf answerBody (S.expr (τ 0) t))))) := by
  let r := Action.inst (S.expr (τ 0) t)
  have fit := S.instFits v.stable t
  have a := fit.formula (mem (rise l) (.var 0))
  have b := fit.formula (prior q (.var 0)).neg
  change Proof hypotheses (.eq _ (S.form τ ((mem (rise l) (.var 0)).instantiate t))) at a
  change Proof hypotheses (.eq _ (S.form τ ((prior q (.var 0)).neg.instantiate t))) at b
  rw [hit] at a
  rw [miss] at b
  exact (Action.instanceEq _ _).eqTrans ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans
    (pairMove 3 a ((r.connective 2 (by decide) (by decide) _ _ _).eqTrans
      (pairMove 3 b (Action.instanceEq _ _).symmEq))))

def lookup (ok : S.Good hypotheses) (v : Admissible hypotheses τ w)
    (G : Template.Ambient hypotheses w)
    (file : HistoryRow (language k) hypotheses w (G.tail 0) (logFormula S τ l q answerBody)) :
    HistoryRow (language k) hypotheses w (G.tail 0)
      (arrow (S.form τ (mem l t)) (arrow (S.form τ (prior q t).neg)
        (instanceOf answerBody (S.expr (τ 0) t)))) := by
  have b := allOk (arrowOk (S.formulaOk ok v.up (mem (rise l) (.var 0)))
    (arrowOk (S.formulaOk ok v.up (prior q (.var 0)).neg) (answerClosed w)))
  let H := G.push b
  have arg := S.exprOk ok _ (v.valid 0) t
  have wf := arrowOk (S.formulaOk ok v (mem l t))
    (arrowOk (S.formulaOk ok v (prior q t).neg) (Instancing.preserves (answerClosed w) arg))
  have e := readBody q l t v S
  let r : Row hypotheses w (H.tail 0) (instanceOf (body q l S τ) (S.expr (τ 0) t)) :=
    ⟨_, specializeRow (H.valid 0) (Translation.moveWell e wf) arg
      (underPrefix (g := G.tail 0) [] (H.valid 0) b)⟩
  exact HistoryRow.apply (HistoryRow.discharge ((r.cast e).history _)) file

def payment : Procedure S [] (.imp (solvent q l) (.imp (mem l t)
    (Inaccessible.Induction.Provenance.funded q t))) := by
  unfold solvent
  rw [← atBalance q t]
  exact .impIntro (.impIntro (lookupStored (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end SeedBook
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
