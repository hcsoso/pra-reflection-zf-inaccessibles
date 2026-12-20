import TimeTravelZF.CertificateProgramBridge

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Pattern (Slots)
open PathCode (binary unary)
open ScannerCode (fixedP)
variable {n m j : Nat} {Δ : List (Formula n)} {slot : Slot n}
variable {x y z b : Term n} {f g h p : Program m}
set_option maxHeartbeats 4000000

namespace compiled

def less (gt : 3 < slot.arity) (r : compiled slot Δ x f) (s : compiled slot Δ y g)
    (u : compiled slot Δ z h) (v : compiled slot Δ b p) :
    compiled slot Δ (GateCode.less x y z b) (ifLt f g h p) :=
  three gt (fixed .ifZero (Nat.lt_of_lt_of_le (by decide : peak .ifZero < 4) gt))
    (two gt (fixed .sub (Nat.lt_of_lt_of_le (by decide : peak .sub < 4) gt)) s r) v u

def selectThree {f g h : Program 3} (gt : 3 < slot.arity)
    (r : compiled slot Δ x f) (s : compiled slot Δ y g) (u : compiled slot Δ z h) :
    compiled slot Δ (GateCode.select 3 x y z) (ifOne f g h) :=
  less gt r (fixed (constNat 3 1) (Nat.lt_of_lt_of_le (by decide : peak (constNat 3 1) < 4) gt))
    u (less gt r (fixed (constNat 3 2) (Nat.lt_of_lt_of_le
      (by decide : peak (constNat 3 2) < 4) gt)) s u)

def nextCode {q : Program 2} (gt : 3 < slot.arity) (r : compiled slot Δ x q) :
    compiled slot Δ (JournalCode.advance x) (TreeScan.Travel.Inputs.step q) :=
  selectThree gt (two gt r (fixed (.proj (n := 3) 0) (by change 0 < slot.arity; omega))
      (fixed (.proj (n := 3) 2) (by change 0 < slot.arity; omega)))
    (fixed (.proj (n := 3) 1) (by change 0 < slot.arity; omega))
    (fixed (Program.succ.apply₁ (.proj (n := 3) 0))
      (Nat.lt_of_lt_of_le (by decide : peak (Program.succ.apply₁ (.proj (n := 3) 0)) < 4) gt))

def getItem := getDefault.apply₂ (Program.leftCode.apply₁ (.proj (n := 2) 1)) (.proj 0)
def getInput := Program.rightCode.apply₁ (.proj (n := 2) 1)

structure EntryRoom (slot : Slot n) : Prop where
  wide : 3 < slot.arity
  item : peak getItem < slot.arity
  input : peak getInput < slot.arity

def verify {q : Program 2} (room : EntryRoom slot) (r : compiled slot Δ x q) :
    compiled slot Δ (JournalCode.verify x) (TreeScan.Travel.Inputs.check (Archive.Entries.step q)) := by
  have e : compiled slot Δ (JournalCode.entry x) (Archive.Entries.step q) :=
    two room.wide r (fixed getItem room.item) (fixed getInput room.input)
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (nextCode room.wide e))

end compiled

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
