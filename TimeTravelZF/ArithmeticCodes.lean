import TimeTravelZF.Pairing
import TimeTravelZF.Translation

set_option autoImplicit false

/-! Natural-number codes for the arithmetic syntax. A constructor tag and its
payload form a nonzero node, so every recursive child has a smaller code.
The arity check uses the free-variable bound already used by the ZF translation. -/

namespace TimeTravelZF.Signed

open Coding (node pair unpair)

private def readPair {α : Type} (n : Nat) (f : Nat → Nat → Option α) : Option α :=
  f (unpair n).1 (unpair n).2

@[simp] private theorem readPair_pair {α : Type} (x y : Nat) (f : Nat → Nat → Option α) :
    readPair (pair x y) f = f x y := by
  simp [readPair]

private def readNode {α : Type} (n : Nat) (f : Nat → Nat → Option α) : Option α :=
  match n with
  | 0 => none
  | k + 1 => readPair k f

@[simp] private theorem readNode_node {α : Type} (tag payload : Nat)
    (f : Nat → Nat → Option α) : readNode (node tag payload) f = f tag payload := by
  simp [node, readNode]

private theorem payload_le_fuel {tag payload fuel : Nat} (h : node tag payload ≤ fuel + 1) :
    payload ≤ fuel :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Coding.right_lt_node tag payload) h)

private def checkedDecode {α : Type} (code : α → Nat) (raw : Nat → Option α)
    (n : Nat) : Option α := do
  let x ← raw n
  if code x = n then some x else none

private theorem checkedDecode_some {α : Type} {code : α → Nat} {raw : Nat → Option α}
    (leftInv : ∀ x, raw (code x) = some x) {n : Nat} {x : α} :
    checkedDecode code raw n = some x ↔ code x = n := by
  constructor
  · intro h
    cases hr : raw n with
    | none => simp [checkedDecode, hr] at h
    | some y =>
      by_cases hy : code y = n
      · have same : y = x := by simpa [checkedDecode, hr, hy] using h
        exact same ▸ hy
      · simp [checkedDecode, hr, hy] at h
  · rintro rfl
    simp [checkedDecode, leftInv]

namespace Term

/-- Code variables, zero, successor, addition and multiplication. -/
def code : Term → Nat
  | .var i => node 0 i
  | .zero => node 1 0
  | .succ a => node 2 a.code
  | .add a b => node 3 (pair a.code b.code)
  | .mul a b => node 4 (pair a.code b.code)

private def decodeFuel : Nat → Nat → Option Term
  | 0, _ => none
  | fuel + 1, n => readNode n fun tag payload ↦
    match tag with
    | 0 => some (.var payload)
    | 1 => some .zero
    | 2 => do return .succ (← decodeFuel fuel payload)
    | 3 => readPair payload fun l r ↦ do
      return .add (← decodeFuel fuel l) (← decodeFuel fuel r)
    | 4 => readPair payload fun l r ↦ do
      return .mul (← decodeFuel fuel l) (← decodeFuel fuel r)
    | _ => none

private theorem decodeFuel_code (a : Term) {fuel : Nat} (h : a.code ≤ fuel) :
    decodeFuel fuel a.code = some a := by
  induction fuel generalizing a with
  | zero =>
    have positive : 0 < a.code := by cases a <;> exact Nat.succ_pos _
    omega
  | succ fuel ih =>
    cases a with
    | var | zero => simp [code, decodeFuel]
    | succ a => simp [code, decodeFuel, ih a (payload_le_fuel h)]
    | add a b | mul a b =>
      have payload : pair a.code b.code ≤ fuel := payload_le_fuel h
      have l := Nat.le_trans (Coding.left_le_pair a.code b.code) payload
      have r := Nat.le_trans (Coding.right_le_pair a.code b.code) payload
      simp [code, decodeFuel, ih a l, ih b r]

/-- Decode a canonical term code. -/
def decode (n : Nat) : Option Term :=
  checkedDecode code (fun k ↦ decodeFuel k k) n

theorem decode_some {n : Nat} {a : Term} : decode n = some a ↔ a.code = n :=
  checkedDecode_some (code := code) (raw := fun k ↦ decodeFuel k k)
    (fun b ↦ decodeFuel_code b (Nat.le_refl _))

@[simp] theorem decode_code (a : Term) : decode a.code = some a :=
  decode_some.mpr rfl

end Term

namespace Atom

/-- Code equality and strict inequality of arithmetic terms. -/
def code : Atom → Nat
  | .eq a b => node 0 (pair a.code b.code)
  | .lt a b => node 1 (pair a.code b.code)

private def decodeRaw (n : Nat) : Option Atom :=
  readNode n fun tag payload ↦
    match tag with
    | 0 => readPair payload fun l r ↦ do return .eq (← Term.decode l) (← Term.decode r)
    | 1 => readPair payload fun l r ↦ do return .lt (← Term.decode l) (← Term.decode r)
    | _ => none

/-- Decode a canonical atom code. -/
def decode (n : Nat) : Option Atom :=
  checkedDecode code decodeRaw n

theorem decode_some {n : Nat} {a : Atom} : decode n = some a ↔ a.code = n :=
  checkedDecode_some (code := code) (raw := decodeRaw)
    (by intro b; cases b <;> simp [code, decodeRaw])

@[simp] theorem decode_code (a : Atom) : decode a.code = some a :=
  decode_some.mpr rfl

end Atom

namespace Formula

/-- Code the atomic, negation, conjunction and existential formula constructors. -/
def code : Formula → Nat
  | .atom d => node 0 d.code
  | .neg a => node 1 a.code
  | .conj a b => node 2 (pair a.code b.code)
  | .ex a => node 3 a.code

private def decodeFuel : Nat → Nat → Option Formula
  | 0, _ => none
  | fuel + 1, n => readNode n fun tag payload ↦
    match tag with
    | 0 => do return .atom (← Atom.decode payload)
    | 1 => do return .neg (← decodeFuel fuel payload)
    | 2 => readPair payload fun l r ↦ do
      return .conj (← decodeFuel fuel l) (← decodeFuel fuel r)
    | 3 => do return .ex (← decodeFuel fuel payload)
    | _ => none

private theorem decodeFuel_code (a : Formula) {fuel : Nat} (h : a.code ≤ fuel) :
    decodeFuel fuel a.code = some a := by
  induction fuel generalizing a with
  | zero =>
    have positive : 0 < a.code := by cases a <;> exact Nat.succ_pos _
    omega
  | succ fuel ih =>
    cases a with
    | atom => simp [code, decodeFuel]
    | neg a | ex a => simp [code, decodeFuel, ih a (payload_le_fuel h)]
    | conj a b =>
      have payload : pair a.code b.code ≤ fuel := payload_le_fuel h
      have l := Nat.le_trans (Coding.left_le_pair a.code b.code) payload
      have r := Nat.le_trans (Coding.right_le_pair a.code b.code) payload
      simp [code, decodeFuel, ih a l, ih b r]

/-- Decode a canonical arithmetic formula code. -/
def decode (n : Nat) : Option Formula :=
  checkedDecode code (fun k ↦ decodeFuel k k) n

theorem decode_some {n : Nat} {a : Formula} : decode n = some a ↔ a.code = n :=
  checkedDecode_some (code := code) (raw := fun k ↦ decodeFuel k k)
    (fun b ↦ decodeFuel_code b (Nat.le_refl _))

@[simp] theorem decode_code (a : Formula) : decode a.code = some a :=
  decode_some.mpr rfl

end Formula

/-- Recognize arithmetic formula codes whose free indices fit in a tuple of length `n`. -/
def FormArithAt (n e : Nat) : Bool :=
  match Formula.decode e with
  | some a => decide (a.arity ≤ n)
  | none => false

/-- Recognize formulas with at most the first variable free. -/
def FormArith (e : Nat) : Bool :=
  FormArithAt 1 e

@[simp] theorem formArithAt_code (n : Nat) (a : Formula) :
    FormArithAt n a.code = decide (a.arity ≤ n) := by
  simp [FormArithAt]

@[simp] theorem formArith_code (a : Formula) :
    FormArith a.code = decide (a.arity ≤ 1) :=
  formArithAt_code 1 a

theorem formArithAt_iff {n e : Nat} :
    FormArithAt n e = true ↔ ∃ a : Formula, a.code = e ∧ a.arity ≤ n := by
  constructor
  · intro h
    cases he : Formula.decode e with
    | none => simp [FormArithAt, he] at h
    | some a =>
      exact ⟨a, Formula.decode_some.mp he, by simpa [FormArithAt, he] using h⟩
  · rintro ⟨a, rfl, ha⟩
    simpa using ha

theorem formArith_iff {e : Nat} :
    FormArith e = true ↔ ∃ a : Formula, a.code = e ∧ a.arity ≤ 1 :=
  formArithAt_iff

end TimeTravelZF.Signed
