import TimeTravelZF.CertificateSessionMinimumSeedPriorLaw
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

open JournalExtension
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open FamilyCode (presence)
open Slot (formulaPeak)
open TreeScan.Travel (mem)
open Template (Row pairMove)
open Inaccessible.Induction (Stored.valid Stored.check)
open ClaimCode.Path (shiftEnv)
open Template (extendShift)
open ClaimCode.Path.ArithmeticRead (directValid)

open Inaccessible.Induction
namespace SeedPrior
variable {w g m p y : Term 2}


def logSlots (z : Fields) (k : Nat) :=
  Pattern.plug (extend (SeedInput.withFormula z k)) (fun _ : Fin 1 => rise (SeedInput.oldLog k))

def logOk (z : Fields) (k : Nat) : Admissible hypotheses (logSlots z k) (.unary .succ width) :=
  (SeedInput.withFormulaOk z k).up.plug _

theorem logAt (z : Fields) (k : Nat) : logSlots z k 0 0 = SeedInput.oldBook z k :=
  Template.Standard.underExpr (SeedInput.withFormula z k) 0 (SeedInput.oldLog k)

def gate (z : Fields) (k : Nat) (P : Ports) (T : Symbols) :=
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  w.ordinaryAtFrame k (fullPorts k Q).guarded

def test (q : Program 1) := prior q (Term.var (n := 1) 0)
def body (z : Fields) (k : Nat) (P : Ports) (T : Symbols) :=
  (z.seedFrame k P T).form (extend (logSlots z k)) (prior (gate z k P T) (.var 0))

def recognized (z : Fields) (k : Nat) (P : Ports) (T : Symbols) :=
  (z.seedFrame k P T).form (logSlots z k) (Stored.valid (test (gate z k P T)) (.var 0))

theorem freshCheck (q : Program 1) :
    Stored.check (test q) (.var (n := 2) 0) = prior q (.var 0) := by
  simp only [Stored.check,test,Inaccessible.Induction.Provenance.prior,Formula.subst,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.subst]

def reshape (z : Fields) (k : Nat) (P : Ports) (T : Symbols) :
    Proof hypotheses (.eq (recognized z k P T)
      (Arithmetic.Certificate.bind (arrow (member (up (SeedInput.oldBook z k))) (body z k P T)))) := by
  let s := z.seedFrame k P T
  let τ := logSlots z k
  have cap : formulaPeak presence + 1 ≤ creditWidth :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  let w := z.catalogFields k (firstPorts k P T)
  have bound : formulaPeak presence < s.arity :=
    Nat.le_trans cap (Nat.le_trans (frameCredit k) (w.frameSize k (fullPorts k (firstPorts k P T)).guarded))
  have e := (logOk z k).stable.shift 0 0 (Nat.le_refl _) 0
  have d : Proof hypotheses (.eq (τ 1 0) (up (τ 0 0))) :=
    e.symmEq.eqTrans (Walk.Action.shiftTerm _ _).symmEq
  have r := memberRead s τ (.var 0) bound
  unfold recognized Stored.valid
  rw [freshCheck,← logAt]
  exact mapTwo .nodeCode (.refl _) (pairMove 3 (r.eqTrans (memberMove d)) (.refl _))

def close (z : Fields) (k : Nat) (P : Ports) (T : Symbols)
    (ctx : Proof hypotheses (envOk (.unary .succ width) g))
    (seen : HistoryRow (language k) hypotheses (.unary .succ width) g (recognized z k P T)) :
    HistoryRow (language k) hypotheses (.unary .succ width) g
      (book (SeedInput.oldBook z k) (z.seedGuard k P T (z.physicalSlots k)) answerBody) := by
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  have hp : Proof hypotheses (well (.unary .succ (.unary .succ width)) (body z k P T)) :=
    (z.seedFrame k P T).formulaOk (w.guardedFrame k (fullPorts k Q)) (logOk z k).up _
  have h := law ctx (memberOk (SeedInput.oldBookOk z k)) hp (answerClosed (.unary .succ width))
  exact HistoryRow.apply (h.history (language k)) (seen.cast (reshape z k P T))

end SeedPrior

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
