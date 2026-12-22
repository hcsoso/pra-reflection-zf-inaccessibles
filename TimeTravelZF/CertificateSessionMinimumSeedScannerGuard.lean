import TimeTravelZF.CertificateSessionMinimumSeedScannerRoot

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Transfer

def guardedBinary (u : Term n) :=
  RootCode.guardTerm (.binary Symbol.valid u (.numeral 2)) u (.numeral (program (.zero 2)))

def checkedBinary (u : Term n) : Proof Δ (symbolOk (.numeral 2) (guardedBinary u)) := by
  refine TreeScan.Orient.split (symbolOk (.numeral 2) u) ?_ ?_
  · exact SeedSymbols.move (RootCode.yes _ _ (.logical (.premise .zero))) (.logical (.premise .zero))
  · exact SeedSymbols.move (RootCode.no _ _ (.logical (.premise .zero))) (fixedSymbol (.zero 2))

theorem binaryEval (ρ : Fin n → Nat) {u : Term n} {p : Program 2}
    (h : eval ρ u = program p) : eval ρ (guardedBinary u) = program p := by
  have e : eval ρ (.binary Symbol.valid u (.numeral 2)) =
      Symbol.valid.eval (Stopping.two (eval ρ u) 2) := rfl
  rw [h,(Symbol.validIff _ _).mpr ⟨p,rfl⟩] at e
  exact (RootCode.guarded _ _ _ e).trans h

def address (u : Term 2) := guardedBinary (OpenCode.assemble u)
def bad : Term 2 := guardedBinary (.binary BookCode.bad (.var 0) (.var 1))
def menu (k : Nat) := RootCode.guardThree (MenuCode.menu k)
def guardedScan (k : Nat) (u : Term 2) :=
  let arm := ScannerCode.closed bad (address u)
  ScannerCode.shared (ScannerCode.scanner (PathCode.either 3 arm (menu k))) (address u)

def scannerOk (k : Nat) (u : Term 2) {Γ : List (Formula 2)} :
    Proof Γ (symbolOk (.numeral 3) (guardedScan k u)) :=
  SeedSymbols.shared (SeedSymbols.scanner (SeedSymbols.either
    (SeedSymbols.closed (checkedBinary _) (checkedBinary _)) (RootCode.guardThreeOk _)))
      (checkedBinary _)

theorem scannerEval (k : Nat) (u : Term 2) (h : Reads u) (A : Signed.Formula) (ok : A.arity ≤ m) :
    eval (Stopping.two m A.code) (guardedScan k u) = program (Volume.controller k A ok) := by
  have addr := binaryEval _ (OpenCode.addressEq ok (h m A ok))
  have hb : eval (Stopping.two m A.code) bad = program (Source.Quote.form (Matrix.bad A m)) :=
    binaryEval _ ((Layout.generic _ _ _).trans (BookCode.badEq m A))
  exact ScannerCode.sharedEq (Matrix.book A ok)
    (ScannerCode.scannerEq (PathCode.eitherEq (ScannerCode.closedEq (Matrix.book A ok) hb addr)
      (RootCode.guardThreeEval _ (MenuCode.menuEq k ok)))) addr

def scanPass (k : Nat) (u : Term 2) {Γ : List (Formula 2)} :
    Proof Γ (.eq (RootCode.guardThree (guardedScan k u)) (guardedScan k u)) :=
  RootCode.yes _ _ (scannerOk k u)

theorem agreement (z : Fields) (k : Nat) (u : Term 2) (h : Reads u)
    (hz : z.symbol = guardedRoot k u) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Pattern.Matches (Stopping.two m A.code) (z.physicalSlots k) (real k (.zero 3) A ok) ∧
    eval (Stopping.two m A.code) (guardedScan k u) = program (Volume.controller k A ok) :=
  ⟨realMatch (show Genuine z k A ok from by unfold Genuine; rw [hz]; exact guardedRootEval k u h m A ok),
    scannerEval k u h A ok⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
