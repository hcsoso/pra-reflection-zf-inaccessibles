import TimeTravelZF.CertificateSessionMinimumExpressScan
import TimeTravelZF.CertificateSessionMinimumSearchFrame
import TimeTravelZF.CertificateSessionMinimumClosePack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Uniform (hypotheses width)
open Uniform.Fields
open Admission.Verify.Issue.Journal.Return.Blueprint
open AnswerCode.Route.Service.Site
open AnswerCode.Route.Service.Site.Trip.Issued
open Template (Ambient)
open Template.Standard (Admissible)
open Pattern (Slots extend)
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

theorem Expressible.stackTail {m : Nat} {w : Term 2} {S : Term 2 → Slot 2} {σ : Slots 2 m}
    (h : Frame S) (ok : ∀ xs, (S xs).Good hypotheses)
    (v : Admissible hypotheses σ w) (G : Term 2 → Ambient hypotheses w) (d : Nat)
    (base : Expressible (fun xs => (G xs).tail d)) (Γ : List (Formula m)) :
    Expressible (fun xs => ((S xs).stack (ok xs) v (G xs) Γ).tail d) := by
  induction Γ with
  | nil => exact base
  | cons A Γ ih => exact Expressible.cons (Expressible.raised d (h.form σ A)) ih

variable (k : Nat) (C : Codes) (P : Slot.Ports) (z : Uniform.Fields) (scan : Term 2 → Term 2)
variable (rest back : Program 3) (orig : Term 29)

def actualLog (xs : Term 2) :=
  let w := fieldsAt k C P z scan xs
  let ch := channelsAt k C P scan xs
  (w.withJournal k ch).screenedJournal k ch

theorem logTail (s : Expressible scan) :
    Expressible (fun xs => ((actualLog k C P z scan xs).opened k).tail 4) :=
  Expressible.opened k z (searchTest k C P z scan)
    (Expressible.journal k z (searchFrame k C P z scan s) (searchScreen k C P z scan)) 3

def frameOK (xs : Term 2) : (slotAt k C P z scan xs).Good hypotheses :=
  (fieldsAt k C P z scan xs).guardedFrame k
    (fullPorts k (responsePorts k (variablePorts k C P scan xs)))

def processAt (xs : Term 2) :=
  Searches.process (fieldsAt k C P z scan xs) k (channelsAt k C P scan xs) rest back (.zero 2)

def trialAt (xs : Term 2) :=
  let D := processAt k C P z scan rest back xs
  let B := Slot.shield D (.var 20) (.var 17) baseState.current (launchInput orig) (.var 27)
  Slot.trial D B (launchInput orig) (.var 27) (requestState orig)

def trialContext (xs : Term 2) :=
  let S := slotAt k C P z scan xs
  let G := ((actualLog k C P z scan xs).opened k).up
  let v := Template.Root.fields (Δ₂ := hypotheses) k Uniform.width z.symbol
  (S.stack (frameOK k C P z scan xs) v.up G (trialAt k C P z scan rest back orig xs)).tail 3

theorem expressContext (s : Expressible scan) :
    Expressible (trialContext k C P z scan rest back orig) :=
  Expressible.stackTail (searchFrame k C P z scan s) (frameOK k C P z scan)
    (Template.Root.fields (Δ₂ := hypotheses) k Uniform.width z.symbol).up
    (fun xs => ((actualLog k C P z scan xs).opened k).up) 3 (logTail k C P z scan s)
    (trialAt k C P z scan rest back orig .zero)

def trialWidth := Pattern.width (FamilyCode.inner Uniform.width) 4
def trialSlots := extend (extend (extend (extend (Layout.slotsFor k z.input))))

theorem template (s : Expressible scan) :
    ∃ G : OpenData 33, ∀ xs, Instantiates G xs (channelsAt k C P scan xs)
      trialWidth (trialContext k C P z scan rest back orig xs) (trialSlots k z) := by
  obtain ⟨u,r⟩ := expressContext k C P z scan rest back orig s
  obtain ⟨v,t⟩ := s.three
  exact ⟨⟨lift trialWidth,u,fun i => lift (trialSlots k z 0 i),v,fun i => lift (P.unary (i.val+2))⟩,
    fun xs => ⟨liftEq _ _,r xs,fun _ => liftEq _ _,t xs,fun _ => liftEq _ _⟩⟩

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
