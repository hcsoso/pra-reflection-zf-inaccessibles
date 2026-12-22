import TimeTravelZF.CertificateScanTableInstall

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open FixedBook (Requirements full)
open Bridge (DirectFits)

namespace FixedLookup
structure Width (t : Slot 2) : Prop where
  room : Room t
  fits : DirectFits t (Slot.registerNode (.var (n := 31) 0)) (Slot.registerContext (.var 0))

def required : Capacity Width := by derive_capacity

/-- Later rules may require additional space for fixed arithmetic deductions. -/
def reader (c : Codes) (d : Nat) : Slot 2 :=
  { c.reader with arity := max required.width d }

variable (c : Codes) (d : Nat) {Δ : List (Formula 2)}

theorem sufficient : Width (reader c d) :=
  required.fits _ (Nat.le_max_left _ _)

def valid : (reader c d).Good Δ := fun i => c.good i

def tailRule := Slot.marker (reader c d).arity
def top := (reader c d).auxiliary ⟨0, Nat.lt_trans (by decide : 0 < 3)
  (sufficient c d).room.book.room.scan.wide⟩

def program := FixedBook.full (tailRule c d) (top c d)
def scan := (reader c d).code (program c d)

def checked : Proof Δ (.eq (RootCode.guardThree (scan c d)) (scan c d)) :=
  RootCode.yes _ _ (Slot.valid (valid c d) (program c d))

end FixedLookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
