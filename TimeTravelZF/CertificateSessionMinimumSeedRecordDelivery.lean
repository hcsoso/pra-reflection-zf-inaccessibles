import TimeTravelZF.CertificateSessionMinimumSeedPayment
import TimeTravelZF.CertificateSessionMinimumSeedRecordLedgerStart
import TimeTravelZF.CertificateSessionMinimumSeedRecordMatch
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
set_option maxHeartbeats 48000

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
variable (books : z.recordBegin k P rest fallback T a σ)
variable (h : Admissible localInputs (Pattern.replace ρ σ) (width.subst ρ))

open ClaimCode.Path.ArithmeticRead (directValid)
open Template (Row)

open AnswerCode.Route.Service (subExpr)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up)

def recordPrefix :=
  [z.recordPayment k P rest fallback T a σ v books,z.recordTransit k P rest fallback T a σ v,
   z.recordBalance k P rest fallback T a σ v books,z.recordArchive k P rest fallback T a σ v books,
   z.recordCycle k P rest fallback T a σ v]

def recordFiles (xs : List (Supply (z.recordLayout k P rest fallback T a σ v))) :=
  z.recordPrefix k P rest fallback T a σ v books ++
    z.recordCertificate k P rest fallback T a σ v :: z.recordDenial k P rest fallback T a σ v :: xs

theorem recordTransitEq :
    (z.recordTransit k P rest fallback T a σ v).formula =
      (z.seedFrame k P T).form (extend σ) ((Frozen.Transit.before k).subst (z.recordMap k P rest fallback T a)) := rfl

theorem recordCycleEq :
    (z.recordCycle k P rest fallback T a σ v).formula =
      (z.seedFrame k P T).form (extend σ) (z.recordCycleFormula k P rest fallback T a) := rfl

attribute [local irreducible] recordTransit recordCycle recordPayment recordArchive recordBalance recordSite


def recordPackage {B : AnswerCode.Route.Compiler.Layout} (root : Site B)
    (s : Slot 2) (ok : s.Good hypotheses) (τ : Pattern.Slots 2 30)
    (u : Admissible localInputs (Pattern.replace ρ τ) (W B))
    (f : Fin 26 → Term 30) (t : Term 30)
    (tree : address (f 22) = t) (eq : B.argument = s.expr (τ 0) t)
    (pay tr bal arc cyc : Supply B) (ys : List (Supply B)) (F : Formula 30)
    (payOk : pay.formula = s.form τ (numberCost t))
    (trOk : tr.formula = s.form τ ((Frozen.Transit.before k).subst f))
    (cycOk : cyc.formula = s.form τ F)
    (room : Trip.cost k ≤ s.arity) :
    Trip.Delivered (Supply.add root ([pay,tr,bal,arc,cyc] ++ ys))
      (relocate s) k (twice (Pattern.replace ρ τ)) F := by
  let arr := Trip.arriveTrial root k s ok τ u f t tree eq pay tr (bal :: arc :: cyc :: ys)
    ((paymentShape s τ t).symm.trans (congrArg previous payOk.symm))
    (congrArg previous trOk.symm) room
  exact Trip.deliver root s ok τ u F [pay,tr,bal,arc] cyc ys cycOk arr

def recordDelivery (xs : List (Supply (z.recordLayout k P rest fallback T a σ v))) :
    let S := Supply.add (z.recordSite k P rest fallback T a σ v) (z.recordFiles k P rest fallback T a σ v books xs)
    Trip.Delivered S (z.serviceSlot k (firstPorts k P T)) k (recordSlots σ)
      (z.recordCycleFormula k P rest fallback T a) := by
  let M := modePorts k (launchPorts k P T.scan)
  let Q := firstPorts k P T
  let w := selected k z M
  let R := fullPorts k Q
  let s := z.seedFrame k P T
  let ok := w.guardedFrame k R
  let root := z.recordSite k P rest fallback T a σ v
  let u := z.recordFrameOk k P rest fallback T a σ v h
  let t := Frozen.callAddress (Term.var (n := 30) 0)
  let pay := z.recordPayment k P rest fallback T a σ v books
  let tr := z.recordTransit k P rest fallback T a σ v
  let bal := z.recordBalance k P rest fallback T a σ v books
  let arc := z.recordArchive k P rest fallback T a σ v books
  let cyc := z.recordCycle k P rest fallback T a σ v
  let ys := z.recordCertificate k P rest fallback T a σ v :: z.recordDenial k P rest fallback T a σ v :: xs
  have tree : address (z.recordMap k P rest fallback T a 22) = t := rfl
  have eq : (z.recordLayout k P rest fallback T a σ v).argument = s.expr (extend σ 0) t := rfl
  exact recordPackage k root s ok (extend σ) u (z.recordMap k P rest fallback T a) t tree eq
    pay tr bal arc cyc ys (z.recordCycleFormula k P rest fallback T a)
    (z.recordPaidFormula k P rest fallback T a σ v books)
    (z.recordTransitEq k P rest fallback T a σ v)
    (z.recordCycleEq k P rest fallback T a σ v)
    (z.roomAt k M).1

def recordIssued (xs : List (Supply (z.recordLayout k P rest fallback T a σ v))) :=
  let M := modePorts k (launchPorts k P T.scan)
  let r := z.recordDelivery k P rest fallback T a σ v books h xs
  r.issue (z.responseRoom k M).issue

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
