import TimeTravelZF.CertificateSessionMinimumSeedSplit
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

namespace SeedPrior
variable {w g m p y : Term 2}


def law (ctx : Proof hypotheses (envOk w g))
    (hm : Proof hypotheses (well (.unary .succ w) m))
    (hp : Proof hypotheses (well (.unary .succ w) p))
    (hy : Proof hypotheses (well (.unary .succ w) y)) :
    Row hypotheses w g (arrow (Arithmetic.Certificate.bind (arrow m p)) (allLines m (Assembly.neg p) y)) := by
  let c := arrowOk hm hp
  let d := allOk c
  let e := arrowOk hm (arrowOk (negOk hp) hy)
  let u := extendEnv d ctx
  let j := extendEnv (Lifting.weaken d) (shiftEnv ctx)
  let k := extendEnv hm j
  let l := extendEnv (negOk hp) k
  let r := reopen l c ⟨_,underPrefix (g := outerCtx g) [Assembly.neg p,m] l (Lifting.weaken d)⟩
  have h := applyRow l hp r.check (underPrefix [Assembly.neg p] l hm)
  have no := applyRow l (bottomOk _) (premise k (negOk hp)) h
  let f : Row hypotheses (.unary .succ w) (cons (raisedGoal (Arithmetic.Certificate.bind (arrow m p))) (outerCtx g))
      (line m (Assembly.neg p) y) :=
    ⟨_,introArithmetic j hm (arrowOk (negOk hp) hy)
      (introArithmetic k (negOk hp) hy (explode l hy no))⟩
  have out := everyRow u e (f.context (extendShift _ _).symmEq).check
  exact ⟨_,introArithmetic ctx d (allOk e) out⟩

end SeedPrior

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
