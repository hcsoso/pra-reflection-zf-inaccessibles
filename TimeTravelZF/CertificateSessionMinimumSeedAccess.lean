import TimeTravelZF.CertificateSessionMinimumSeedRecordLayout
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

def seedAddress := Frozen.callAddress (Term.var (n := 30) 0)
def seedLog :=
  Slot.resultLogFree (z.seedRun k P rest fallback T.scan (.zero 2))
    a.p a.labels a.base a.aux a.word a.src

def seedLogReturn :
    let R := fullPorts k (firstPorts k P T)
    let w := z.catalogFields k (firstPorts k P T)
    let G := z.answerScope k P rest fallback T a σ v
    let S := w.frame k R.guarded
    let log := z.seedLog k P rest fallback T a
    Row hypotheses (.unary .succ width) (G.tail 0)
      (S.form (extend σ) (Dynamic.Session.returnsTo (w.ordinaryAtFrame k R.guarded)
        (rise a.base) log)) := by
  let R := fullPorts k (firstPorts k P T)
  let Q := R.guarded
  let w := z.catalogFields k (firstPorts k P T)
  let D := w.screenedService k Q rest fallback (.zero 2)
  let u := (w.withJournal k Q).screenedJournal k Q
  let S := w.frame k Q
  have room := w.sessionRoom k (reserveScreen (receiverPorts k (firstPorts k P T)) k)
  have r := S.logTraceFree D (raw := w.rawAt k Q) (adm := w.siteAtFrame k Q)
    room.sets.toSeedRoom rfl (w.guardedFrame k R) v
    (u.launching k) a.p a.labels a.base a.aux a.table a.word a.src
  have e := z.catalogInspection k (firstPorts k P T) (.var 0) (extend (extend σ))
  exact r.cast (mapTwo .nodeCode (.refl _) (pairMove 3 (.refl _)
    (pairMove 3 (pairMove 3 e.symmEq (.refl bottom)) (.refl _))))


def seedAccess :
    let R := fullPorts k (firstPorts k P T)
    let w := z.catalogFields k (firstPorts k P T)
    let G := z.answerScope k P rest fallback T a σ v
    let S := w.frame k R.guarded
    let σ := extend σ
    let t := seedAddress
    Row hypotheses (.unary .succ width) (G.tail 0)
      (S.form σ (mem (rise a.base) t)) ×
    Row hypotheses (.unary .succ width) (G.tail 0)
      (S.form σ (w.numberAbsent k R.guarded t)) := by
  let R := fullPorts k (firstPorts k P T)
  let Q := R.guarded
  let w := z.catalogFields k (firstPorts k P T)
  let D := w.screenedService k Q rest fallback (.zero 2)
  let u := (w.withJournal k Q).screenedJournal k Q
  let S := w.frame k Q
  let t := seedAddress
  have room := w.sessionRoom k (reserveScreen (receiverPorts k (firstPorts k P T)) k)
  have r := S.resultAccessFree D (raw := w.rawAt k Q) (adm := w.siteAtFrame k Q)
    room.sets.toSeedRoom rfl rfl (w.guardedFrame k R) v
    (u.launching k) a.p a.labels a.base a.aux a.table a.word a.src
  have e := z.catalogInspection k (firstPorts k P T) t (extend σ)
  exact ⟨r.1, r.2.cast (pairMove 3 e.symmEq (.refl bottom))⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
