import TimeTravelZF.CertificateSessionMinimumSeedPayment
import TimeTravelZF.CertificateSessionMinimumSeedReduction
import TimeTravelZF.CertificateSessionMinimumRootSlots
import TimeTravelZF.CertificateJournalLogCast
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

open JournalExtension
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)
open FamilyCode (presence)
open Slot (formulaPeak)

def seedBookEq {m : Nat} {u : Term 2} (s : Slot 2) (ok : s.Good hypotheses)
    (cap : formulaPeak presence < s.arity) {τ : Slots 2 m} (h : Admissible hypotheses τ u)
    (l : Term m) (q : Program 1) (b : Term 2) :
    Proof hypotheses (.eq (logFormula s τ l q b)
      (book (s.expr (τ 0) l) (s.form (extend τ) (prior q (.var 0)).neg) b)) := by
  let f : Fin 1 → Term m := fun _ => l
  have e := (s.plugOk ok h f).stable.shift 0 0 (Nat.le_refl _) 0
  have d : Proof hypotheses (.eq (s.expr (τ 1) l) (up (s.expr (τ 0) l))) :=
    e.symmEq.eqTrans (Walk.Action.shiftTerm _ _).symmEq
  have r := memberRead s τ l cap
  exact mapTwo .nodeCode (.refl _) (pairMove 3 (r.eqTrans (memberMove d)) (.refl _))

def seedGuard :=
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  let q := w.ordinaryAtFrame k (fullPorts k Q).guarded
  (z.seedFrame k P T).form (extend (extend σ)) (prior q (.var 0)).neg

include v in
def seedGuardOk : Proof hypotheses (well (.unary .succ (.unary .succ width))
    (z.seedGuard k P T σ)) :=
  let Q := firstPorts k P T
  let w := z.catalogFields k Q
  (z.seedFrame k P T).formulaOk (w.guardedFrame k (fullPorts k Q)) v.up.up _

include v in
def seedBookMove :
    let Q := firstPorts k P T
    let w := z.catalogFields k Q
    let R := fullPorts k Q
    let S := z.seedFrame k P T
    let q := w.ordinaryAtFrame k R.guarded
    Proof hypotheses (.eq (logFormula S (extend σ) (rise a.base) q answerBody)
      (book (S.expr (extend σ 0) (rise a.base)) (z.seedGuard k P T σ) answerBody)) := by
  intro Q w R S q
  have cap : formulaPeak presence + 1 ≤ creditWidth :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  exact seedBookEq S (w.guardedFrame k R)
    (Nat.le_trans cap (Nat.le_trans (frameCredit k) (w.frameSize k R.guarded)))
    v.up (rise a.base) q answerBody

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
