import TimeTravelZF.CertificateSessionMinimumSeedProposalSplit
import TimeTravelZF.CertificateSessionMinimumSeedScannerSafeSetup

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

def span := max capacity.width (Slot.variableCapacity 29).width

structure Space (d : Nat) : Prop where
  wide : 3 < d
  fits : span ≤ d

theorem enough {d : Nat} (le : span ≤ d) : Space d := by
  let S : Slot 2 := ⟨d, fun _ => .zero, fun _ => .zero⟩
  have l : capacity.width ≤ d := (Nat.max_le.mp le).1
  exact ⟨(capacity.fits S l).scan.wide,le⟩

variable (k d : Nat) (u : Term 2)

def frame : Slot 2 :=
  ⟨d, fun
    | 0 => ScannerCode.closed bad (address u)
    | 1 => Safe.menu k
    | _+2 => PathCode.table (address u),
  fun _ => .zero⟩

def good {Γ : List (Formula 2)} : (frame k d u).Good Γ
  | 0 => SeedSymbols.closed (checkedBinary _) (checkedBinary _)
  | 1 => Safe.valid (Specialize.extra k) _ _ _
  | _+2 => SeedSymbols.table (checkedBinary _)

variable {d} (fit : Space d)

include fit in
theorem plain : Plain (frame k d u) := capacity.fits _ (Nat.max_le.mp fit.fits).1
include fit in
theorem lookup : Slot.VariableRoom 29 (frame k d u) :=
  (Slot.variableCapacity 29).fits _ (Nat.max_le.mp fit.fits).2

def leaf (d : Nat) := Slot.marker d
def choices (fit : Space d) : Program 3 := Program.comp (.proj ⟨0,Nat.lt_trans (by decide : 0 < 3) fit.wide⟩) (Slot.blanks d)
def outer (fit : Space d) : Program 3 := Program.comp (.proj ⟨1,Nat.lt_trans (by decide : 1 < 3) fit.wide⟩) (Slot.blanks d)
def scannerAt (fit : Space d) := assembled (leaf d) (choices fit) (outer fit)
def scheme (fit : Space d) := branches (leaf d) (choices fit) (outer fit) (.var (n := 31) 0)

def mainCode (S : Slot 2) {Γ : List (Formula 2)} :
    compiled S Γ S.symbol (Slot.marker S.arity) := by
  unfold Slot.compiled
  rw [Slot.replaceMarker]
  exact .refl _

def auxCode (S : Slot 2) (i : Fin S.arity) {Γ : List (Formula 2)} :
    compiled S Γ (S.symbols (i.val+1)) (S.auxiliary i) := by
  unfold Slot.compiled
  rw [Slot.replaceAuxiliary]
  exact .refl _

def first {Γ : List (Formula 2)} :
    compiled (frame k d u) Γ (ScannerCode.closed bad (address u)) (leaf d) := mainCode (frame k d u)

def second {Γ : List (Formula 2)} :
    compiled (frame k d u) Γ (Safe.menu k) (choices fit) :=
  auxCode (frame k d u) ⟨0, Nat.lt_trans (by decide : 0 < 3) fit.wide⟩

def last {Γ : List (Formula 2)} :
    compiled (frame k d u) Γ (PathCode.table (address u)) (outer fit) :=
  auxCode (frame k d u) ⟨1, Nat.lt_trans (by decide : 1 < 3) fit.wide⟩

def scanCompiled {Γ : List (Formula 2)} :
    compiled (frame k d u) Γ (Safe.guardedScan k u) (scannerAt fit) := by
  unfold Safe.guardedScan scannerAt assembled inner
  have a := first (Γ := Γ) k (d := d) u
  have b := second (Γ := Γ) k u fit
  have c := last (Γ := Γ) k u fit
  have t := full (plain k u fit) (either (plain k u fit) a b) c
  exact t

def goal {Γ : List (Formula 2)} (σ : Slots 2 31) :
    Proof Γ (.eq ((frame k d u).form σ (Slot.launchLaw (scannerAt fit) (.var 0) .falsum))
      ((symbols (Safe.guardedScan k u)).statement (combined 29) σ)) := by
  let a := symbols (Safe.guardedScan k u)
  let U := a.view (combined 29)
  let q := a.head (combined 29)
  have eq : Proof Γ (.eq ((frame k d u).code (scannerAt fit)) (U.code q)) := by
    exact (Proof.symmEq (scanCompiled k u fit)).eqTrans
      ((Safe.scanPass k u).symmEq.eqTrans (mainCode U))
  exact transport (U := frame k d u) (V := U) (p := scannerAt fit) (q := q)
    (A := .falsum) (B := .falsum) σ (lookup k u fit) (Slot.Launch.readerRoom 29 U rfl) eq
    (.refl Assembly.bottom)

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode
