import TimeTravelZF.CertificateScanTableTransportTrial

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open FixedBook (Requirements full)
open Bridge (DirectFits)

structure LastRoom (s : Slot 2) : Prop where
  scan : Space s
  fits : DirectFits s (Slot.registerNode (.var (n := 31) 0)) (Slot.registerContext (.var 0))

structure ReaderRoom (s : Slot 2) : Prop where
  req : Requirements s
  fits : DirectFits s (Slot.registerNode (.var (n := 31) 0)) (Slot.registerContext (.var 0))

def lastCapacity : Capacity LastRoom := by derive_capacity
def readerCapacity : Capacity ReaderRoom := by derive_capacity

/-- The inner rule and the outer lookup can vary independently. The
interpreter for this deduction needs neither ticket nor reply symbols. -/
structure Codes where
  residual : Term 2
  lookup : Term 2

namespace Codes
variable (c : Codes) {Δ : List (Formula 2)}

def reader : Slot 2 :=
  ⟨readerCapacity.width, (fun
    | 0 => RootCode.guardThree c.residual
    | _+1 => RootCode.guardThree c.lookup), fun _ => .zero⟩

def good : c.reader.Good Δ
  | 0 => RootCode.guardThreeOk _
  | _+1 => RootCode.guardThreeOk _

theorem room : ReaderRoom c.reader := readerCapacity.fits _ (Nat.le_refl _)

def residualRule := Slot.marker c.reader.arity

def outerTable := c.reader.auxiliary ⟨0, Nat.lt_trans (by decide : 0 < 3) c.room.req.room.scan.wide⟩

def controller := c.reader.code (full c.residualRule c.outerTable)

def withScan (P : Slot.Ports) (a : Term 2) : Slot.Ports :=
  { P with scan := a, minimumArity := max P.minimumArity lastCapacity.width }

def ports (P : Slot.Ports) := withScan P c.controller

def accepted : Proof Δ (.eq (RootCode.guardThree c.controller) c.controller) :=
  RootCode.yes _ _ (Slot.valid c.good (full c.residualRule c.outerTable))

end Codes
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
