import TimeTravelZF.CertificateAdmissionTransport

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Admission.Verify
open Program Stopping Coding PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open TreeScan.Travel.Inputs
open TreeScan.Travel.Funding (required)
open Archive.Links (sourceF)
open Parameter.Gates
open Template (Row)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2}
variable {p q : Program 1} {t x y z : Term n}
set_option maxHeartbeats 1200000

open Template (pairMove)
open SourceProgram.Checked.AllowanceRead (call)
open SourceProgram.Checked.NumeralOrder (bound)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Slot (compiled peak)
variable {Δ : List (Formula 2)} {a b c w g r u : Term 2}

def channels (d : Nat) (a b : Term 2) : Slot 2 where
  arity := d
  symbols _ := .numeral (program (.zero 3))
  unarySymbols j := if j = 0 then a else b

def guarded (h : Room (channels n a b))
    (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (ha : Proof Δ (symbolOk .one a)) (hb : Proof Δ (symbolOk .one b)) :
    Row Δ w g (rule a b r) := by
  let D := channels n a b
  have ok : D.Good Δ := fun _ => fixedSymbol (.zero 3)
  let u : Program D.arity := .proj ⟨0, Nat.lt_trans (by decide) h.wide⟩
  have k : compiled D Δ b (Slot.unaryMark u) := by
    rw [compiled,Slot.markCode]
    exact (RootCode.yes _ _ hb).symmEq
  have l : compiled D Δ a (Slot.unaryMark (.zero D.arity)) := by
    rw [compiled,Slot.markCode]
    exact (RootCode.yes _ _ ha).symmEq
  exact compile h ok k l ctx hr

def deduction (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (ha : Proof Δ (symbolOk .one a)) (hb : Proof Δ (symbolOk .one b)) :
    Row Δ w g (rule a b r) :=
  guarded (n := capacity.width) (capacity.fits _ (Nat.le_refl _)) ctx hr ha hb

end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
