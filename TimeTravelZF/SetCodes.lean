import TimeTravelZF.Pairing
import TimeTravelZF.SetProof

set_option autoImplicit false

/-! Natural-number codes for ZF formulas, axiom instances and proof scripts.
A node carries a constructor tag and its payload. Each recursive field has a
smaller code than its node, which bounds the fuel needed to decode it. -/

namespace TimeTravelZF.ZF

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

/-- An accepted input must be the code of the object returned by its decoder. -/
private def canonical {α : Type} (code : α → Nat) (raw : Nat → Option α) (n : Nat) : Option α :=
  do
    let x ← raw n
    if code x = n then some x else none

private theorem canonical_some {α : Type} {code : α → Nat} {raw : Nat → Option α}
    (leftInv : ∀ x, raw (code x) = some x) {n : Nat} {x : α} :
    canonical code raw n = some x ↔ code x = n := by
  constructor
  · intro h
    cases hr : raw n with
    | none => simp [canonical, hr] at h
    | some y =>
      by_cases hy : code y = n
      · have same : y = x := by simpa [canonical, hr, hy] using h
        exact same ▸ hy
      · simp [canonical, hr, hy] at h
  · rintro rfl
    simp [canonical, leftInv]

namespace Formula

/-- Code formula constructors in the order equality, membership, negation, conjunction
and existential quantification. -/
def code : Formula → Nat
  | .eq i j => node 0 (pair i j)
  | .mem i j => node 1 (pair i j)
  | .neg A => node 2 A.code
  | .conj A B => node 3 (pair A.code B.code)
  | .ex A => node 4 A.code

private def decodeFuel : Nat → Nat → Option Formula
  | 0, _ => none
  | fuel + 1, n => readNode n fun tag payload ↦
    match tag with
    | 0 => readPair payload fun i j ↦ some (.eq i j)
    | 1 => readPair payload fun i j ↦ some (.mem i j)
    | 2 => do return .neg (← decodeFuel fuel payload)
    | 3 => readPair payload fun l r ↦ do
      return .conj (← decodeFuel fuel l) (← decodeFuel fuel r)
    | 4 => do return .ex (← decodeFuel fuel payload)
    | _ => none

private theorem decodeFuel_code (A : Formula) {fuel : Nat} (h : A.code ≤ fuel) :
    decodeFuel fuel A.code = some A := by
  induction fuel generalizing A with
  | zero =>
    have positive : 0 < A.code := by cases A <;> exact Nat.succ_pos _
    omega
  | succ fuel ih =>
    cases A with
    | eq | mem => simp [code, decodeFuel]
    | neg A => simp [code, decodeFuel, ih A (payload_le_fuel h)]
    | conj A B =>
      have payload : pair A.code B.code ≤ fuel := payload_le_fuel h
      have l := Nat.le_trans (Coding.left_le_pair A.code B.code) payload
      have r := Nat.le_trans (Coding.right_le_pair A.code B.code) payload
      simp [code, decodeFuel, ih A l, ih B r]
    | ex A => simp [code, decodeFuel, ih A (payload_le_fuel h)]

def decode (n : Nat) : Option Formula :=
  canonical code (fun k ↦ decodeFuel k k) n

theorem decode_some {n : Nat} {A : Formula} : decode n = some A ↔ A.code = n :=
  canonical_some (code := code) (raw := fun k ↦ decodeFuel k k)
    (fun B ↦ decodeFuel_code B (Nat.le_refl _))

@[simp] theorem decode_code (A : Formula) : decode A.code = some A :=
  decode_some.mpr rfl

end Formula

namespace AxiomInstance

/-- Fixed axioms use tags zero through six. Schema instances also store the
parameter count and the code of the matrix. -/
def code : AxiomInstance → Nat
  | .extensionality => node 0 0
  | .empty => node 1 0
  | .pairing => node 2 0
  | .union => node 3 0
  | .powerSet => node 4 0
  | .infinity => node 5 0
  | .regularity => node 6 0
  | .separation n A => node 7 (pair n A.code)
  | .replacement n A => node 8 (pair n A.code)

private def decodeRaw (n : Nat) : Option AxiomInstance :=
  readNode n fun tag payload ↦
    match tag with
    | 0 => some .extensionality
    | 1 => some .empty
    | 2 => some .pairing
    | 3 => some .union
    | 4 => some .powerSet
    | 5 => some .infinity
    | 6 => some .regularity
    | 7 => readPair payload fun k a ↦ do return .separation k (← Formula.decode a)
    | 8 => readPair payload fun k a ↦ do return .replacement k (← Formula.decode a)
    | _ => none

def decode (n : Nat) : Option AxiomInstance :=
  canonical code decodeRaw n

theorem decode_some {n : Nat} {I : AxiomInstance} : decode n = some I ↔ I.code = n :=
  canonical_some (code := code) (raw := decodeRaw) (by intro J; cases J <;> simp [code, decodeRaw])

@[simp] theorem decode_code (I : AxiomInstance) : decode I.code = some I :=
  decode_some.mpr rfl

end AxiomInstance

namespace Script

/-- Code a script by its rule and its principal formulas, indices, axioms or subtrees. -/
def code : Script → Nat
  | .clash A => node 0 A.code
  | .refl i => node 1 i
  | .replace i j B => node 2 (pair i (pair j B.code))
  | .ax I => node 3 I.code
  | .arbitrary d => node 4 d.code
  | .unpack A B d => node 5 (pair A.code (pair B.code d.code))
  | .split A B l r => node 6 (pair A.code (pair B.code (pair l.code r.code)))
  | .witness A d => node 7 (pair A.code d.code)
  | .instanceAt A i d => node 8 (pair A.code (pair i d.code))
  | .doubleNeg A d => node 9 (pair A.code d.code)
  | .cut A l r => node 10 (pair A.code (pair l.code r.code))

private def decodeFuel : Nat → Nat → Option Script
  | 0, _ => none
  | fuel + 1, n => readNode n fun tag payload ↦
    match tag with
    | 0 => do return .clash (← Formula.decode payload)
    | 1 => some (.refl payload)
    | 2 => readPair payload fun i rest ↦ readPair rest fun j b ↦ do
      return .replace i j (← Formula.decode b)
    | 3 => do return .ax (← AxiomInstance.decode payload)
    | 4 => do return .arbitrary (← decodeFuel fuel payload)
    | 5 => readPair payload fun a rest ↦ readPair rest fun b d ↦ do
      return .unpack (← Formula.decode a) (← Formula.decode b) (← decodeFuel fuel d)
    | 6 => readPair payload fun a rest ↦ readPair rest fun b children ↦
      readPair children fun l r ↦ do
        return .split (← Formula.decode a) (← Formula.decode b)
          (← decodeFuel fuel l) (← decodeFuel fuel r)
    | 7 => readPair payload fun a d ↦ do
      return .witness (← Formula.decode a) (← decodeFuel fuel d)
    | 8 => readPair payload fun a rest ↦ readPair rest fun i d ↦ do
      return .instanceAt (← Formula.decode a) i (← decodeFuel fuel d)
    | 9 => readPair payload fun a d ↦ do
      return .doubleNeg (← Formula.decode a) (← decodeFuel fuel d)
    | 10 => readPair payload fun a children ↦ readPair children fun l r ↦ do
      return .cut (← Formula.decode a) (← decodeFuel fuel l) (← decodeFuel fuel r)
    | _ => none

private theorem decodeFuel_code (d : Script) {fuel : Nat} (h : d.code ≤ fuel) :
    decodeFuel fuel d.code = some d := by
  induction fuel generalizing d with
  | zero =>
    have positive : 0 < d.code := by cases d <;> exact Nat.succ_pos _
    omega
  | succ fuel ih =>
    cases d with
    | clash | refl | replace | ax => simp [code, decodeFuel]
    | arbitrary d => simp [code, decodeFuel, ih d (payload_le_fuel h)]
    | unpack A B d =>
      have payload : pair A.code (pair B.code d.code) ≤ fuel := payload_le_fuel h
      have rest := Nat.le_trans (Coding.right_le_pair _ _) payload
      have child := Nat.le_trans (Coding.right_le_pair B.code d.code) rest
      simp [code, decodeFuel, ih d child]
    | split A B l r =>
      have payload : pair A.code (pair B.code (pair l.code r.code)) ≤ fuel := payload_le_fuel h
      have rest := Nat.le_trans (Coding.right_le_pair _ _) payload
      have children := Nat.le_trans (Coding.right_le_pair _ _) rest
      have lh := Nat.le_trans (Coding.left_le_pair l.code r.code) children
      have rh := Nat.le_trans (Coding.right_le_pair l.code r.code) children
      simp [code, decodeFuel, ih l lh, ih r rh]
    | witness A d =>
      have payload : pair A.code d.code ≤ fuel := payload_le_fuel h
      have child := Nat.le_trans (Coding.right_le_pair A.code d.code) payload
      simp [code, decodeFuel, ih d child]
    | instanceAt A i d =>
      have payload : pair A.code (pair i d.code) ≤ fuel := payload_le_fuel h
      have rest := Nat.le_trans (Coding.right_le_pair _ _) payload
      have child := Nat.le_trans (Coding.right_le_pair i d.code) rest
      simp [code, decodeFuel, ih d child]
    | doubleNeg A d =>
      have payload : pair A.code d.code ≤ fuel := payload_le_fuel h
      have child := Nat.le_trans (Coding.right_le_pair A.code d.code) payload
      simp [code, decodeFuel, ih d child]
    | cut A l r =>
      have payload : pair A.code (pair l.code r.code) ≤ fuel := payload_le_fuel h
      have children := Nat.le_trans (Coding.right_le_pair _ _) payload
      have lh := Nat.le_trans (Coding.left_le_pair l.code r.code) children
      have rh := Nat.le_trans (Coding.right_le_pair l.code r.code) children
      simp [code, decodeFuel, ih l lh, ih r rh]

def decode (n : Nat) : Option Script :=
  canonical code (fun k ↦ decodeFuel k k) n

theorem decode_some {n : Nat} {d : Script} : decode n = some d ↔ d.code = n :=
  canonical_some (code := code) (raw := fun k ↦ decodeFuel k k)
    (fun e ↦ decodeFuel_code e (Nat.le_refl _))

@[simp] theorem decode_code (d : Script) : decode d.code = some d :=
  decode_some.mpr rfl

end Script

/-- The numerical predicate that `p` codes a proof of the closed conclusion. -/
def PrfZF (p conclusion : Nat) : Bool :=
  match Script.decode p, Formula.decode conclusion with
  | some d, some A => d.proves A
  | _, _ => false

/-- The numerical predicate that `p` codes a refutation of the empty context. -/
def ContradictionZF (p : Nat) : Bool :=
  match Script.decode p with
  | some d => d.contradiction
  | none => false

@[simp] theorem prfZF_code (d : Script) (A : Formula) :
    PrfZF d.code A.code = d.proves A := by
  simp [PrfZF]

@[simp] theorem contradictionZF_code (d : Script) :
    ContradictionZF d.code = d.contradiction := by
  simp [ContradictionZF]

theorem prfZF_iff {p conclusion : Nat} :
    PrfZF p conclusion = true ↔
      ∃ (d : Script) (A : Formula), d.code = p ∧ A.code = conclusion ∧ d.proves A = true := by
  constructor
  · intro h
    cases hp : Script.decode p with
    | none => simp [PrfZF, hp] at h
    | some d =>
      cases ha : Formula.decode conclusion with
      | none => simp [PrfZF, hp, ha] at h
      | some A =>
        exact ⟨d, A, Script.decode_some.mp hp, Formula.decode_some.mp ha, by
          simpa [PrfZF, hp, ha] using h⟩
  · rintro ⟨d, A, rfl, rfl, h⟩
    simpa using h

theorem contradictionZF_iff {p : Nat} :
    ContradictionZF p = true ↔ ∃ d : Script, d.code = p ∧ d.contradiction = true := by
  constructor
  · intro h
    cases hp : Script.decode p with
    | none => simp [ContradictionZF, hp] at h
    | some d => exact ⟨d, Script.decode_some.mp hp, by simpa [ContradictionZF, hp] using h⟩
  · rintro ⟨d, rfl, h⟩
    simpa using h

end TimeTravelZF.ZF
