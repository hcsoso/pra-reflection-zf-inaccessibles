import TimeTravelZF.CertificateCeilingParts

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

open SourceProgram.Checked.NumeralOrder (boundOk leftMove)
open ClaimCode.Matching (headArgs)
open Slot.compiled (two fixed)
namespace Ceiling

open TreeScan.Travel.Funding (demand)
open Fuel (addP certified)
open Scan.MP

def addEq (p q : Program 2) (a b : Term 2) :
    Proof Δ (.eq (.binary (addP p q) a b) (plus (.binary p a b) (.binary q a b))) := by
  let xs := slots a b
  exact wrapAt 3 (wrapAt 2 (wrapAt (program .add) (pairAt (.refl (.app p xs))
    (pairAt (.refl (.app q xs)) (constantAt 0 xs)))))

def callEq (e : Proof Δ (.eq a b)) (r : Term 2) :
    Proof Δ (.eq (call a r) (call b r)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _)))

def partAt {l m : Program 2} (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (hl : Proof Δ (certified l a b)) (hm : Proof Δ (certified m a b)) (right : Bool) :
    Row Δ w g (bound (call (.binary (addP l m) a b) r)
      (call (if right then .binary m a b else .binary l a b) r)) :=
  (project ctx hr hl hm right).cast (leftMove (callEq (addEq l m a b).symmEq r) _)

def extract (k : Nat) (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (a b : Term 2) :
    Row Δ w g (bound (call (.binary (Fuel.price k) a b) r)
      (call (.binary Fuel.allowance a b) r)) := by
  have l := Fuel.fixedOk (Δ := Δ) Fuel.overhead a b
  have m := Fuel.fixedOk (Δ := Δ) (demand Fuel.arg) a b
  have h := Fuel.allowanceOk (Δ := Δ) a b
  have t := Fuel.fixedOk (Δ := Δ) (Fuel.fixed k) a b
  have inner := Fuel.addOk m h
  have mid := Fuel.addOk inner t
  let lo := partAt ctx hr m h true
  let side := partAt ctx hr inner t false
  let outer := partAt ctx hr l mid true
  let short := chain ctx (callOk mid hr) (callOk inner hr) (callOk h hr) side lo
  exact chain ctx (callOk (Fuel.addOk l mid) hr) (callOk mid hr) (callOk h hr) outer short

end Ceiling
end TimeTravelZF.Arithmetic.Certificate.Admission.Verify
