import TimeTravelZF.CertificateSessionMinimumShared

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {m j : Nat}

/-- The bound is chosen before the width of the launch slot is known.
    Once the slot is wide enough, the same object has identical syntax
    in both frames. -/
structure Budget (P : Slot 2 → Slot 2 → Prop) where
  width : Nat
  fits : ∀ {S T : Slot 2}, Shared S T → width ≤ S.arity → P S T

variable {P Q R : Slot 2 → Slot 2 → Prop}

def Budget.map (a : Budget P) (f : ∀ {S T}, Shared S T → P S T → R S T) : Budget R :=
  ⟨a.width,fun h w => f h (a.fits h w)⟩

def Budget.pair (a : Budget P) (b : Budget Q) : Budget (fun S T => P S T ∧ Q S T) :=
  ⟨max a.width b.width,fun h w => ⟨a.fits h (Nat.max_le.mp w).1,b.fits h (Nat.max_le.mp w).2⟩⟩

abbrev Head (f : Slot 2 → Program m) :=
  Budget (fun S T => S.code (f S) = T.code (f S))
abbrev Vector (v : Slot 2 → Arguments m j) :=
  Budget (fun S T => S.many (v S) = T.many (v S))
abbrev Item (x : Slot 2 → Term m) :=
  Budget (fun S T => Keeps S T (x S))
abbrev Law (x : Slot 2 → Formula m) :=
  Budget (fun S T => Preserves S T (x S))

def size (j : Nat) : Budget (fun S _ => j < S.arity) := ⟨j+1,fun _ h => h⟩
def constant (f : Program m) : Head (fun _ => f) :=
  ⟨peak f + 1,fun h w => h.fixed f w⟩
def expression (x : Term m) : Item (fun _ => x) :=
  ⟨termPeak x + 1,fun h w => h.term x w⟩
def fixedLaw (x : Formula m) : Law (fun _ => x) :=
  ⟨formulaPeak x + 1,fun h w => h.form x w⟩

def scanner : Head (fun S => marker S.arity) := ⟨0,fun h _ => h.scan⟩

def nil : Vector (fun _ => (Arguments.nil : Arguments m 0)) := ⟨0,fun _ _ => rfl⟩
def consArg {f : Slot 2 → Program m} {v : Slot 2 → Arguments m j}
    (a : Head f) (b : Vector v) : Vector (fun S => .cons (f S) (v S)) :=
  (a.pair b).map (by
    intro S T _ e
    rw [many,many,e.1,e.2])

def compose {f : Slot 2 → Program j} {v : Slot 2 → Arguments m j}
    (a : Head f) (b : Vector v) : Head (fun S => .comp (f S) (v S)) :=
  ((size j).pair (a.pair b)).map (fun h e => h.comp e.1 e.2.1 e.2.2)

def apply1 {f : Slot 2 → Program 1} {x : Slot 2 → Program m}
    (a : Head f) (hx : Head x) :
    Head (fun S => (f S).apply₁ (x S)) :=
  compose a (consArg hx nil)

def apply2 {f : Slot 2 → Program 2} {x y : Slot 2 → Program m}
    (a : Head f) (hx : Head x) (hy : Head y) :
    Head (fun S => (f S).apply₂ (x S) (y S)) :=
  compose a (consArg hx (consArg hy nil))

def apply3 {f : Slot 2 → Program 3} {x y z : Slot 2 → Program m}
    (a : Head f) (hx : Head x) (hy : Head y) (hz : Head z) :
    Head (fun S => (f S).apply₃ (x S) (y S) (z S)) :=
  compose a (consArg hx (consArg hy (consArg hz nil)))

variable {x y a b : Slot 2 → Program m}

def lt (hx : Head x) (hy : Head y) (ha : Head a) (hb : Head b) :
    Head (fun S => ifLt (x S) (y S) (a S) (b S)) :=
  apply3 (constant .ifZero) (apply2 (constant .sub) hy hx) hb ha

def choose (hx : Head x) (ha : Head a) (hb : Head b) :
    Head (fun S => Program.ifOne (x S) (a S) (b S)) :=
  lt hx (constant (constNat m 1)) hb (lt hx (constant (constNat m 2)) ha hb)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Shared