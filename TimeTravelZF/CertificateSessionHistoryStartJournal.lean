import TimeTravelZF.CertificateSessionHistoryStartLog
import TimeTravelZF.CertificateSessionHistoryStartChoice
import TimeTravelZF.CertificateScreenJournal

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (pairMove)
open Inaccessible.Induction
variable {Δ : List (Formula 2)} {x y : Term 2}
set_option maxHeartbeats 120000
set_option pp.maxSteps 80

namespace LaunchLog

open Slot.Launch (Symbols TestPlan)
open Slot (Ports)
variable {m : Nat}

def scanChoice (c : Symbols) (K : TestPlan m) (pass : Proof Δ (.eq x .one)) :
    Proof Δ (.eq (RootCode.guardThree c.scan) (c.select K x).scan) := by
  have e : Proof Δ (.eq (c.select K x).scan ((c.view K).code (c.head K))) :=
    RootCode.yes _ _ pass
  rw [Symbols.head,Slot.replaceMarker] at e
  exact e.symmEq

def gateChoice (c : Symbols) (K : TestPlan m) (pass : Proof Δ (.eq x .one)) :
    Proof Δ (.eq (RootCode.gate c.gate) (c.select K x).gate) := by
  have e : Proof Δ (.eq (c.select K x).gate ((c.view K).code (c.unary K))) :=
    RootCode.yes _ _ pass
  rw [Symbols.unary,Slot.markCode] at e
  exact e.symmEq

variable (z : Fields) (k : Nat) (P : Ports)

def journalAt (s : Term 2) :=
  let Q := { P with scan := s }
  (z.withJournal k Q).screenedJournal k Q

def saved (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (z.withJournal k { P with scan := x }).log
      (z.withJournal k { P with scan := y }).log) := by
  let σ := Layout.slotsFor k z.input
  exact ((Slot.PortAgreement.installed P e).frame z k).formulas σ σ (fun _ _ => .refl _)
    (z.sourceFormula k { P with scan := x })

def file (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (journalAt z k P x).log (journalAt z k P y).log) :=
  pairMove 2 (Slot.PortAgreement.record (FamilyCode.inner width) (saved z k P e))
    (.refl (z.siteCode k (z.screenCode k P)))

def openFile (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (((journalAt z k P x).opened k).up.up.tail 0)
      (((journalAt z k P y).opened k).up.up.tail 0)) :=
  opened z k (file z k P e) 1

end LaunchLog
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
