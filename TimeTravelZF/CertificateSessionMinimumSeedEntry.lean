import TimeTravelZF.CertificateSessionMinimumSeedOutcome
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



open Dynamic.Session
open Dynamic.Session.Seed (ordinary routeSchema)

namespace SeedInput

/-- The row, proof, labels, and table keep their positions in the
    controller. The six cells for an incoming call hold its arguments. -/
def args (D : Dynamic.Session) : SeedArgs :=
  let call := Seed.prepared D (.var 20) baseState.current (.var 11) (.var 12)
    (.var 13) (.var 14) (.var 15) (.var 16) (.var 10) (.var 19)
  let word := Frozen.initialWord (.var 11) (.var 12) (.var 10) (.var 17) (.var 18)
    (.var 13) (.var 19) (.var 14) (.var 15) (.var 16)
  ⟨.var 20,.var 17,.var 10,call,.var 27,word,baseState.current⟩

def requirement (D : Dynamic.Session) :=
  ordinary D (.var 20) baseState.current (.var 17) (.var 27)
    (.var 11) (.var 12) (.var 10) (.var 18) (.var 13) (.var 19) (.var 14) (.var 15) (.var 16)

def start (D : Dynamic.Session) {S : Slot 2} (room : Restart.Cutoff.Guarded.Return.Room D.k S)
    (lt : Slot.formulaPeak (routeSchema D.k) < S.arity) (init : D.init = Frozen.requestInit) :
    Procedure S [] (.imp (requirement D) ((args D).opened D)) :=
  .impIntro (Seed.openRequest (D := D) room lt init (.logical (.premise .zero)))

end SeedInput

def buildEntry (v : Admissible hypotheses σ width)
    (lt : Slot.formulaPeak (routeSchema k) < (z.seedFrame k P T).arity)
    (source : let D := z.seedRun k P rest fallback T.scan (.zero 2)
              HistoryRow (language k) hypotheses width (((z.seedFields k P T).launching k).tail 0)
                ((z.seedFrame k P T).form σ (SeedInput.requirement D))) :
    let D := z.seedRun k P rest fallback T.scan (.zero 2)
    z.seedEntry k P rest fallback T (SeedInput.args D) σ := by
  let Q := modePorts k (launchPorts k P T.scan)
  let w := selected k z Q
  let R := fullPorts k (responsePorts k Q)
  let D := z.seedRun k P rest fallback T.scan (.zero 2)
  let G := (z.seedFields k P T).launching k
  let t := w.bind k R.guarded
  let step := SeedInput.start D (S := z.seedFrame k P T)
    (t.returns k (frameWidth k) (frameController k)) lt rfl
  let row := step.run (w.guardedFrame k R) v G
  exact (row.history (language k)).apply source

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
