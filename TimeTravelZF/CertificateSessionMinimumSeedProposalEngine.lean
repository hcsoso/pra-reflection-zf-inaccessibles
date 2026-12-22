import TimeTravelZF.CertificateSessionMinimumSeedProposalFrame
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineJoint

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open TreeScan
open Slot (compiled peak)
open ScannerCode (fixedP)
variable {n : Nat} {Δ : List (Formula n)} {S : Slot n}
variable {x y z : Term n} {p q r : Program 3}
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
set_option pp.maxSteps 180

open Uniform.Fields.SeedScanner
open Slot.Launch (symbols combined transport)
open Pattern (Slots)

namespace ForEngine
variable (E : Engines)
variable (k d : Nat) (u : Term 2)

def frame : Slot 2 :=
  ⟨d, fun
    | 0 => ScannerCode.closed bad (address u)
    | 1 => E.menu k
    | _+2 => PathCode.table (address u),
  fun _ => .zero⟩

def good {Γ : List (Formula 2)} : (frame E k d u).Good Γ
  | 0 => SeedSymbols.closed (checkedBinary _) (checkedBinary _)
  | 1 => E.valid (Specialize.extra k) _ _ _
  | _+2 => SeedSymbols.table (checkedBinary _)

variable {d} (fit : Space d)

include fit in
theorem plain : Plain (frame E k d u) := capacity.fits _ (Nat.max_le.mp fit.fits).1
include fit in
theorem lookup : Slot.VariableRoom 29 (frame E k d u) :=
  (Slot.variableCapacity 29).fits _ (Nat.max_le.mp fit.fits).2

def first {Γ : List (Formula 2)} :
    compiled (frame E k d u) Γ (ScannerCode.closed bad (address u)) (leaf d) := mainCode (frame E k d u)

def second {Γ : List (Formula 2)} :
    compiled (frame E k d u) Γ (E.menu k) (choices fit) :=
  auxCode (frame E k d u) ⟨0, Nat.lt_trans (by decide : 0 < 3) fit.wide⟩

def last {Γ : List (Formula 2)} :
    compiled (frame E k d u) Γ (PathCode.table (address u)) (outer fit) :=
  auxCode (frame E k d u) ⟨1, Nat.lt_trans (by decide : 1 < 3) fit.wide⟩

def scanCompiled {Γ : List (Formula 2)} :
    compiled (frame E k d u) Γ (E.guardedScan k u) (scannerAt fit) := by
  unfold Engines.guardedScan scannerAt assembled inner
  have a := first (Γ := Γ) E k (d := d) u
  have b := second (Γ := Γ) E k u fit
  have c := last (Γ := Γ) E k u fit
  have t := full (plain E k u fit) (either (plain E k u fit) a b) c
  exact t

def goal {Γ : List (Formula 2)} (σ : Slots 2 31) :
    Proof Γ (.eq ((frame E k d u).form σ (Slot.launchLaw (scannerAt fit) (.var 0) .falsum))
      ((symbols (E.guardedScan k u)).statement (combined 29) σ)) := by
  let a := symbols (E.guardedScan k u)
  let U := a.view (combined 29)
  let q := a.head (combined 29)
  have eq : Proof Γ (.eq ((frame E k d u).code (scannerAt fit)) (U.code q)) := by
    exact (Proof.symmEq (scanCompiled E k u fit)).eqTrans
      ((E.scanPass k u).symmEq.eqTrans (mainCode U))
  exact transport (U := frame E k d u) (V := U) (p := scannerAt fit) (q := q)
    (A := .falsum) (B := .falsum) σ (lookup E k u fit) (Slot.Launch.readerRoom 29 U rfl) eq
    (.refl Assembly.bottom)

end ForEngine
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
