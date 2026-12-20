import TimeTravelZF.CertificateParameterSymbol

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m j k : Nat} {Δ : List (Formula n)} {w x y : Term n}

/-- A marked composition is a placeholder for a ternary symbol. Its
defining equation cannot be used when transferring a proof. -/
structure Slot (n : Nat) where
  arity : Nat
  symbols : Nat → Term n
  unarySymbols : Nat → Term n

namespace Slot
variable (p : Slot n)

def symbol := p.symbols 0

/-- Only the syntactic head selects a parameter. The head is never evaluated. -/
def channel : Program j → Nat
  | .proj i => i.val + 1
  | _ => 0

def marked (m j : Nat) := m = 3 ∧ j = p.arity
instance (m j : Nat) : Decidable (p.marked m j) := by unfold marked; infer_instance

/-- Only a nullary composition of the reserved width at the base of
a unary recursion selects a unary parameter. -/
def recTag (d : Nat) : {j : Nat} → Program j → Option Nat
  | 0, @Program.comp q _ f _ => if q = d then some (channel f) else none
  | _, _ => none

def unmarkedBase (d : Nat) (f : Program j) : Prop :=
  match recTag d f with
  | none => True
  | some _ => False

theorem tagNone {d : Nat} {f : Program j} (h : unmarkedBase d f) : recTag d f = none := by
  unfold unmarkedBase at h
  cases e : recTag d f <;> simp_all

theorem tagArity {d i : Nat} {f : Program j} (h : recTag d f = some i) : j = 0 := by
  cases j with
  | zero => rfl
  | succ => simp [recTag] at h

def recOutput (f : Program j) (x y : Term n) :=
  match recTag p.arity f with
  | none => recursion x y
  | some i => RootCode.gate (p.unarySymbols i)

mutual
  def code : {m : Nat} → Program m → Term n
    | _, .zero i => .numeral (program (.zero i))
    | _, .succ => .numeral (program .succ)
    | _, .proj i => .numeral (program (.proj i))
    | _, @Program.comp q l f xs =>
      if p.marked l q then p.symbols (channel f) else Fuel.compose (.numeral q) (code f) (many xs)
    | _, .recNat f g => p.recOutput f (code f) (code g)
  def many : {m j : Nat} → Arguments m j → Term n
    | _, _, .nil => .zero
    | _, _, .cons f fs => cons (code f) (many fs)
end

theorem recCode (f : Program j) (g : Program (j+2)) (h : unmarkedBase p.arity f) :
    p.code (.recNat f g) = recursion (p.code f) (p.code g) := by
  rw [code,recOutput,tagNone h]

def Good (Δ : List (Formula n)) := ∀ i, Proof Δ (symbolOk (.numeral 3) (p.symbols i))

variable {p : Slot n}

mutual
  def valid (h : p.Good Δ) {m : Nat} (f : Program m) :
      Proof Δ (symbolOk (.numeral m) (p.code f)) := by
    match f with
    | .zero i => exact fixedSymbol (.zero i)
    | .succ => exact fixedSymbol .succ
    | .proj i => exact fixedSymbol (.proj i)
    | @Program.comp q l f xs =>
      rw [code]
      by_cases e : p.marked l q
      · rw [ite_eq_left e,e.1]
        exact h (channel f)
      · rw [ite_eq_right e]
        exact composition (valid h f) (validMany h xs)
    | .recNat f g =>
      rw [code,recOutput]
      cases e : recTag p.arity f with
      | none => exact recOk (valid h f) (valid h g)
      | some i =>
        simp only [tagArity e]
        exact RootCode.gateOk _
  def validMany (h : p.Good Δ) {m j : Nat} (fs : Arguments m j) :
      Proof Δ (Fuel.vector (.numeral m) (p.many fs) (.numeral j)) := by
    match fs with
    | .nil => exact Fuel.nilVector _
    | .cons f fs => exact Fuel.consVector (valid h f) (validMany h fs)
end

def blanks : (d : Nat) → Arguments 3 d
  | 0 => .nil
  | d+1 => .cons (.zero 3) (blanks d)

def marker (d : Nat) : Program 3 := .comp (.zero d) (blanks d)

theorem replaceMarker (p : Slot n) : p.code (marker p.arity) = p.symbol := by
  rw [marker,code,ite_eq_left (show p.marked 3 p.arity from ⟨rfl,rfl⟩)]
  rfl

def auxiliary (i : Fin p.arity) : Program 3 := .comp (.proj i) (blanks p.arity)

theorem replaceAuxiliary (p : Slot n) (i : Fin p.arity) :
    p.code (p.auxiliary i) = p.symbols (i.val + 1) := by
  rw [auxiliary,code,ite_eq_left (show p.marked 3 p.arity from ⟨rfl,rfl⟩)]
  rfl

end Slot
end TimeTravelZF.Arithmetic.Certificate.Parameter
