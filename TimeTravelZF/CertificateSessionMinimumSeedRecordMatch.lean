import TimeTravelZF.CertificateSessionMinimumSeedRecordSupplies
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

open AnswerCode.Route.Service (liftProof localValid subPlug packedArgs)
open Template.Bundle (Family shifted shiftOk)
variable (h : Admissible localInputs (Pattern.replace ρ σ) (width.subst ρ))

open ClaimCode.Path.ArithmeticRead (directValid)
open Template (Row)

open AnswerCode.Route.Service (subExpr)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)

def recordLocal (i : Fin 4) := (z.firstVector k P T i).subst ρ
def recordArgs := shifted (shifted (z.recordLocal k P T))

def recordLocalOk : ∀ i, Proof localInputs (expression (.unary .succ (width.subst ρ)) (z.recordLocal k P T i)) := by
  intro i
  let w := z.catalogFields k (firstPorts k P T)
  have p := liftProof (shiftOk ((w.startValid k).valid 0) i)
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one] at p
  exact p

def recordArgsOk : ∀ i, Proof localInputs
    (expression (layer (z.recordLayout k P rest fallback T a σ v)) (z.recordArgs k P T i)) :=
  shiftOk (shiftOk (z.recordLocalOk k P T))

def recordMatch :
    let M := modePorts k (launchPorts k P T.scan)
    Proof localInputs (.eq (Supply.lift (z.recordDenial k P rest fallback T a σ v))
      ((chosen (Ξ := localInputs) k z M rest fallback (.zero 2)).denial.atArgs (z.recordArgs k P T))) := by
  intro M
  let D := chosen (Ξ := localInputs) k z M rest fallback (.zero 2)
  have e := ((chosenData (Ξ := localInputs) k z M rest fallback (.zero 2)).denied k).instantiate
    (z.firstVector k P T)
  change Proof localInputs (.eq (raisedGoal (raisedGoal
    ((((rootData k z M).extension k).deny.atArgs (z.firstVector k P T)).subst ρ))) _)
  rw [e]
  let u := z.recordLocalOk k P T
  exact (mapTwo Shift.form (D.denial.raise u) (.refl .zero)).eqTrans (D.denial.raise (shiftOk u))

def recordAlignment (x : Term 30) (i : Fin 4)
    (e : Proof hypotheses (.eq ((z.seedFrame k P T).expr (extend σ 0) x) (z.firstVector k P T i))) :
    Proof localInputs (.eq ((z.serviceSlot k (firstPorts k P T)).expr (recordSlots σ 0) x)
      (z.recordArgs k P T i)) := by
  let S := z.serviceSlot k (firstPorts k P T)
  let τ := Pattern.replace ρ (extend σ)
  have ok := z.recordFrameOk k P rest fallback T a σ v h
  have move (d : Nat) : Proof localInputs (.eq (up (S.expr (τ d) x)) (S.expr (τ (d+1)) x)) :=
    (Walk.Action.shiftTerm _ _).eqTrans
      (S.copyExpr .shift .zero _ _ (ok.stable.shift d 0 (Nat.zero_le d)) x)
  have j := liftProof e
  rw [Formula.subst,subExpr] at j
  exact (move 1).symmEq.eqTrans (raiseMatch ((move 0).symmEq.eqTrans (raiseMatch j)))


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
