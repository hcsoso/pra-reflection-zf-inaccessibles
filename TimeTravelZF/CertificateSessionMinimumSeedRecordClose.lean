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

open Slot (formulaPeak)

def recordClose {B : AnswerCode.Route.Compiler.Layout} (files : List (Supply B))
    {S : Site (Supply.expand B files)}
    {s : Slot 2} {τ : Pattern.Slots 2 30} {q : Fin 4 → Term 2}
    (D : Dynamic.Session) (index : D.k = k)
    (p b x y t prev : Term 30)
    (paid : S.Paid s) (ok : Admissible localInputs τ (layer B))
    (gt : 3 < s.arity)
    (room : formulaPeak (Frozen.Transit.issueLaw k) < s.arity)
    (headroom : headerWidth k ≤ s.arity)
    (bound : formulaPeak (Dynamic.Cycle.law k) < s.arity)
    (cert : S.fact (s.form τ (D.certified p b x y t prev)))
    (valid : ∀ i, Proof localInputs (expression (layer B) (q i)))
    (start : Proof localInputs (.eq (s.expr (τ 0) prev) (q 0)))
    (input : Proof localInputs (.eq (s.expr (τ 0) p) (q 1)))
    (price : Proof localInputs (.eq (s.expr (τ 0) (.unary D.fuel p)) (q 2)))
    (tab : Proof localInputs (.eq (s.expr (τ 0) y) (q 3)))
    (no : S.fact ((chosen (Ξ := localInputs) k z P rest fallback (.zero 2)).denial.atArgs q))
    (origin : Term 2) :
    let slots := Trip.patch paid (s.plug τ (D.transitMap p x y t))
    let ν := s.plug τ (D.cycleMap p x y t)
    Resources S k slots →
    HeaderBound localInputs k (layer B) (ν 0 21) origin →
    S.Active k ν →
    Records S (language k) (chosen k z P rest fallback (.zero 2)) ν →
    HistoryRow (language k) localInputs (layer B) (S.inside.tail 0) bottom := by
  subst k
  intro slots ν res budget active records
  let plan := chosen (Ξ := localInputs) D.k z P rest fallback (.zero 2)
  let prem := certifiedPremises (q := q) D plan paid gt room headroom bound ok p b x y t prev
    start input price tab valid cert (Row.history no (language D.k)) res
  exact z.concludeTrial D.k P rest fallback (.zero 2) (S := S) (s := s) (v := τ) (q := q)
    (input := origin) D rfl p x y t paid ok headroom valid
    input price tab active res budget records prem

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
