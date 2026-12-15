import TimeTravelZF.Game
import TimeTravelZF.Pairing
import TimeTravelZF.Projection

set_option autoImplicit false

/-! Each nonempty history stores its previous history and its last move in one pair.
The code for the previous history is strictly smaller than the code for the whole
history. Decoding recovers the moves in their original order. -/

namespace TimeTravelZF.Game

open Coding (node pair unpair)

private def readPair {α : Type} (n : Nat) (f : Nat → Nat → Option α) : Option α :=
  f (unpair n).1 (unpair n).2

@[simp] private theorem readPair_pair {α : Type} (x y : Nat) (f : Nat → Nat → Option α) :
    readPair (pair x y) f = f x y := by
  simp [readPair]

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

namespace Move

/-- Encode each move with its rule tag and all its indices or counts. -/
def code : Move → Nat
  | .draw base count => node 0 (pair base count)
  | .trip x z y t pivot => node 1 (pair x (pair z (pair y (pair t pivot))))

private def decodeRaw : Nat → Option Move
  | 0 => none
  | p + 1 => readPair p fun tag payload ↦
    match tag with
    | 0 => readPair payload fun base count ↦ some (.draw base count)
    | 1 => readPair payload fun x rest ↦ readPair rest fun z rest ↦
      readPair rest fun y rest ↦ readPair rest fun t pivot ↦ some (.trip x z y t pivot)
    | _ => none

/-- Decode a move code. A decoded move can still fail the game rules. -/
def decode (n : Nat) : Option Move :=
  checkedDecode code decodeRaw n

theorem decode_some {n : Nat} {m : Move} : decode n = some m ↔ m.code = n :=
  checkedDecode_some (code := code) (raw := decodeRaw)
    (by intro m; cases m <;> simp [code, node, decodeRaw])

@[simp] theorem decode_code (m : Move) : decode m.code = some m :=
  decode_some.mpr rfl

end Move

/-- Encode the empty history by zero and append each next move as one node. -/
def historyCode (h : List Move) : Nat :=
  h.foldl (fun prefixCode m ↦ node prefixCode m.code) 0

@[simp] theorem historyCode_nil : historyCode [] = 0 := rfl

@[simp] theorem historyCode_snoc (h : List Move) (m : Move) :
    historyCode (h ++ [m]) = node (historyCode h) m.code := by
  simp [historyCode, List.foldl_append]

private def decodeHistoryFuel : Nat → Nat → Option (List Move)
  | 0, 0 => some []
  | 0, _ + 1 => none
  | _ + 1, 0 => some []
  | fuel + 1, p + 1 => readPair p fun earlier last ↦ do
    let h ← decodeHistoryFuel fuel earlier
    let m ← Move.decode last
    return h ++ [m]

private theorem decodeHistoryFuel_reverse (h : List Move) {fuel : Nat}
    (hFuel : historyCode h.reverse ≤ fuel) :
    decodeHistoryFuel fuel (historyCode h.reverse) = some h.reverse := by
  induction h generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons m h ih =>
    simp only [List.reverse_cons, historyCode_snoc] at hFuel ⊢
    cases fuel with
    | zero =>
      have positive : 0 < node (historyCode h.reverse) m.code := Nat.succ_pos _
      omega
    | succ fuel =>
      have earlier : historyCode h.reverse ≤ fuel :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Coding.left_lt_node _ _) hFuel)
      simp [node, decodeHistoryFuel, ih earlier]

/-- Decode a canonical history code. -/
def decodeHistory (n : Nat) : Option (List Move) :=
  checkedDecode historyCode (fun k ↦ decodeHistoryFuel k k) n

theorem decodeHistory_some {n : Nat} {h : List Move} :
    decodeHistory n = some h ↔ historyCode h = n := by
  apply checkedDecode_some (code := historyCode) (raw := fun k ↦ decodeHistoryFuel k k)
  intro k
  have lower : historyCode k.reverse.reverse ≤ historyCode k := by simp
  simpa only [List.reverse_reverse] using decodeHistoryFuel_reverse k.reverse lower

@[simp] theorem decodeHistory_code (h : List Move) : decodeHistory (historyCode h) = some h :=
  decodeHistory_some.mpr rfl

/-- A code is legal for `N` when `N` is positive and the decoded history runs successfully. -/
def legalCode (N n : Nat) : Bool :=
  match decodeHistory n with
  | some h => decide (0 < N) && (run N (seed N) h).isSome
  | none => false

/-- Test a genuine proper prefix between the two decoded histories. -/
def properCode (n m : Nat) : Bool :=
  match decodeHistory n, decodeHistory m with
  | some h, some k => h.isPrefixOf k && decide (h.length < k.length)
  | _, _ => false

@[simp] theorem legalCode_code (N : Nat) (h : List Move) :
    legalCode N (historyCode h) = true ↔ Legal N h := by
  simp [legalCode, Legal, Option.isSome_iff_exists]

@[simp] theorem properCode_code (h k : List Move) :
    properCode (historyCode h) (historyCode k) = true ↔ Proper h k := by
  simp only [properCode, decodeHistory_code, Bool.and_eq_true, List.isPrefixOf_iff_prefix,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨suffix, rfl⟩, shorter⟩
    exact ⟨suffix, List.length_pos_iff.mp (by simpa using shorter), rfl⟩
  · rintro ⟨suffix, nonempty, rfl⟩
    exact ⟨⟨suffix, rfl⟩, by simpa using List.length_pos_iff.mpr nonempty⟩

theorem legalCode_invalid {N n : Nat} (h : decodeHistory n = none) : legalCode N n = false := by
  simp [legalCode, h]

theorem properCode_invalid_left {n m : Nat} (h : decodeHistory n = none) :
    properCode n m = false := by
  simp [properCode, h]

theorem properCode_invalid_right {n m : Nat} (h : decodeHistory m = none) :
    properCode n m = false := by
  cases left : decodeHistory n with
  | none => exact properCode_invalid_left left
  | some _ => simp [properCode, left, h]

theorem legalCode_iff {N n : Nat} :
    legalCode N n = true ↔ ∃ h, historyCode h = n ∧ Legal N h := by
  constructor
  · intro ok
    cases h : decodeHistory n with
    | none => simp [legalCode_invalid h] at ok
    | some k =>
      have codeEq := decodeHistory_some.mp h
      exact ⟨k, codeEq, (legalCode_code N k).mp (codeEq.symm ▸ ok)⟩
  · rintro ⟨h, rfl, ok⟩
    exact (legalCode_code N h).mpr ok

theorem properCode_iff {n m : Nat} :
    properCode n m = true ↔ ∃ h k, historyCode h = n ∧ historyCode k = m ∧ Proper h k := by
  constructor
  · intro ok
    cases hn : decodeHistory n with
    | none => simp [properCode_invalid_left hn] at ok
    | some h =>
      cases hm : decodeHistory m with
      | none => simp [properCode_invalid_right hm] at ok
      | some k =>
        have hCode := decodeHistory_some.mp hn
        have kCode := decodeHistory_some.mp hm
        exact ⟨h, k, hCode, kCode, (properCode_code h k).mp (hCode.symm ▸ kCode.symm ▸ ok)⟩
  · rintro ⟨h, k, rfl, rfl, ok⟩
    exact (properCode_code h k).mpr ok

end TimeTravelZF.Game
