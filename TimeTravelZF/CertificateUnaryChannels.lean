import TimeTravelZF.CertificateServiceRun

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {m n d : Nat}

/-- A unary channel uses the base of a recursion so ordinary compiled
unary compositions still have their defining equations. -/
def emptyArgs : (d : Nat) → Arguments 0 d
  | 0 => .nil
  | i+1 => .cons (.zero 0) (emptyArgs i)

def nullBase (f : Program d) : Program 0 := .comp f (emptyArgs d)
def unaryMark (f : Program d) : Program 1 := .recNat (nullBase f) (.zero 2)

theorem baseTag (f : Program d) : recTag d (nullBase f) = some (channel f) := by
  simp [nullBase,recTag]

theorem markCode (slot : Slot n) (f : Program slot.arity) :
    slot.code (unaryMark f) = RootCode.gate (slot.unarySymbols (channel f)) := by
  rw [unaryMark,code,recOutput,baseTag]

theorem blockedBase (f : Program d) : ¬ unmarkedBase d (nullBase f) := by
  simp [unmarkedBase,baseTag]

theorem blockedZero (f : Program d) (xs : Fin 0 → Term m) :
    ¬ safeEq d (.recZero (nullBase f) (.zero 2) xs) :=
  blockedBase f

theorem blockedSucc (f : Program d) (xs : Fin 0 → Term m) (x : Term m) :
    ¬ safeEq d (.recSucc (nullBase f) (.zero 2) xs x) :=
  blockedBase f

theorem ordinaryComposition {q : Nat} (p : Program q) (gs : Arguments 1 q) (xs : Fin 1 → Term m) :
    safeEq d (.comp p gs xs) :=
  fun h => (by decide : 1 ≠ 3) h.1

namespace Ports
variable (P : Ports) (k d : Nat)

def priceChannel : Program 1 := unaryMark (.zero (P.slots k d).arity)
def siteChannel : Program 1 := unaryMark (.proj
  (⟨0, Nat.lt_trans (by decide) (P.room k d).wide⟩ : Fin (P.slots k d).arity))

theorem priceCode :
    (P.slots k d).code (P.priceChannel k d) = RootCode.gate (P.unary 0) :=
  markCode _ _
theorem siteCode :
    (P.slots k d).code (P.siteChannel k d) = RootCode.gate (P.unary 1) :=
  markCode _ _

end Ports
end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
