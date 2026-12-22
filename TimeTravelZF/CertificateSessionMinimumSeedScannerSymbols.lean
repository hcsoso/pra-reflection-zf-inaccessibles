import TimeTravelZF.CertificateSessionMinimumRootSemantic
import TimeTravelZF.CertificateMenuBook
import TimeTravelZF.CertificateSessionSeedController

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

def scanCode (k : Nat) (u : Term 2) := ScannerCode.controller u (MenuCode.menu k)
def rootCode (k : Nat) (u : Term 2) := OpenCode.root k u

def Reads (u : Term 2) := ∀ (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m), OpenCode.Reads A ok u

theorem simultaneous (k : Nat) (u : Term 2) (h : Reads u) (m : Nat) (A : Signed.Formula)
    (ok : A.arity ≤ m) :
    eval (two m A.code) (rootCode k u) = program (Specialize.rootProgram k A ok) ∧
    eval (two m A.code) (scanCode k u) = program (Volume.controller k A ok) :=
  ⟨OpenCode.rootEq k ok (h m A ok), ScannerCode.controllerEq k ok (h m A ok) (MenuCode.menuEq k ok)⟩

theorem pairExists : ∃ u : Term 2, Reads u := Uniform.readProgram

theorem aligned (k : Nat) (z : Fields) (u : Term 2) (h : Reads u)
    (hz : z.symbol = rootCode k u) (m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Pattern.Matches (Stopping.two m A.code) (z.physicalSlots k) (real k (.zero 3) A ok) ∧
    eval (two m A.code) (RootCode.guardThree (scanCode k u)) = program (Volume.controller k A ok) := by
  have pair := simultaneous k u h m A ok
  exact ⟨realMatch (show Genuine z k A ok from by unfold Genuine; rw [hz]; exact pair.1),
    RootCode.guardThreeEval _ pair.2⟩

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
