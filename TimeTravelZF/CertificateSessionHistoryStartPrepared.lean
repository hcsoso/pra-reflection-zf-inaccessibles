import TimeTravelZF.CertificateSessionHistoryStartJournal

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (pairMove)
open Inaccessible.Induction
variable {Δ : List (Formula 2)} {x y : Term 2}
set_option maxHeartbeats 280000
set_option pp.maxSteps 90

namespace LaunchLog

open Slot.Launch (Symbols TestPlan)
open Slot (Ports)
variable {m : Nat}

open Template (HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open FamilyCode (inner)
variable (z : Fields) (k : Nat) (P : Ports)

def frameAt (s : Term 2) := z.frame k { P with scan := s }
def baseAt (s : Term 2) := ((journalAt z k P s).opened k).up.up

variable (τ : Slots 2 m) (Γ : List (Formula m))

def stackAt (s : Term 2) :=
  (frameAt z k P s).language.stack τ ((baseAt z k P s).tail 0) Γ

def stackTransfer (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (stackAt z k P τ Γ x) (stackAt z k P τ Γ y)) :=
  ((Slot.PortAgreement.installed P e).frame z k).context τ τ (fun _ _ => .refl _)
    (openFile z k P e) Γ

variable (c : Symbols) (K : TestPlan m) (code : Term 2)

def launchWidth := Term.unary .succ (.unary .succ (inner width))
def initial (c : Symbols) := RootCode.guardThree (RootCode.guardThree c.scan)

def checkAt :=
  c.offer K (Inaccessible.Induction.language k) τ launchWidth
    (stackAt z k P τ Γ (initial c)) code

def chosen := c.select K (checkAt z k P τ Γ c K code).test
def active := RootCode.guardThree (chosen z k P τ Γ c K code).scan

def testTransfer (e : Proof Δ (.eq (checkAt z k P τ Γ c K code).test .one)) :
    Proof Δ (.eq (stackAt z k P τ Γ (initial c)) (stackAt z k P τ Γ (active z k P τ Γ c K code))) :=
  stackTransfer z k P τ Γ (Slot.PortAgreement.protect (scanChoice c K e))

/-- The offered certificate is checked in the context computed from the
    proposed scanner. A passing check reconstructs the actual context. -/
def prepared (v : Admissible hypotheses τ launchWidth)
    (ok : (frameAt z k P (active z k P τ Γ c K code)).Good hypotheses) :
    let s := active z k P τ Γ c K code
    HistoryRow (Inaccessible.Induction.language k) hypotheses launchWidth
      (stackAt z k P τ Γ s) ((chosen z k P τ Γ c K code).statement K τ) := by
  let s := active z k P τ Γ c K code
  let H := (frameAt z k P s).stack ok v (baseAt z k P s) Γ
  have eq := (frameAt z k P s).stackEq ok v (baseAt z k P s) Γ
  have transfer := testTransfer z k P τ Γ c K code
    (Δ := Formula.eq (checkAt z k P τ Γ c K code).test .one :: hypotheses) (.logical (.premise .zero))
  unfold stackAt at transfer
  rw [← eq] at transfer
  have row := c.certified K (Inaccessible.Induction.language k) τ launchWidth
    (stackAt z k P τ Γ (initial c)) code v H transfer
  unfold H at row
  rw [eq] at row
  exact row

end LaunchLog
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
