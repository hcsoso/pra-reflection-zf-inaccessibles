import TimeTravelZF.SetCodes
import TimeTravelZF.PairBounds

/-!
# Checking ZF proof scripts one rule at a time

The stack stores raw proof codes alongside their variable counts and contexts.
The sum of these codes decreases on every successful expansion. This gives a
fixed iteration bound even when a rule introduces two independent branches.
Only formula fields and axiom instances are decoded during expansion.
-/

set_option autoImplicit false

namespace TimeTravelZF.ZF.ScriptStack

open Coding (node pair unpair)

structure Frame where
  code : Nat
  vars : Nat
  ctx : Context

/-- A pending script is correct for this particular context. -/
def Valid (f : Frame) : Prop :=
  ∃ d : Script, d.code = f.code ∧ d.check f.vars f.ctx = true

def All : List Frame → Prop
  | [] => True
  | f :: rest => Valid f ∧ All rest

def weight : List Frame → Nat
  | [] => 0
  | f :: rest => f.code + weight rest

def test (P : Prop) [Decidable P] (children : List Frame) : Option (List Frame) :=
  if P then some children else none

private theorem test_eq {P : Prop} [Decidable P] {xs ys : List Frame} :
    test P xs = some ys ↔ P ∧ xs = ys := by
  by_cases h : P <;> simp [test, h]

/-- Decode the principal formulas and apply the local rule. A child script is
passed on as a number. The old context is lifted at each fresh variable. -/
def expandAt (n : Nat) (Γ : Context) (tag p : Nat) : Option (List Frame) :=
  let a := (unpair p).1
  let r := (unpair p).2
  let b := (unpair r).1
  let q := (unpair r).2
  match tag with
  | 0 => do
    let A ← Formula.decode p
    test (A ∈ Γ ∧ A.neg ∈ Γ) []
  | 1 => test (Formula.neg (.eq p p) ∈ Γ) []
  | 2 => do
    let B ← Formula.decode q
    test (B.Scoped (n + 1) ∧ Formula.eq a b ∈ Γ ∧ B.instantiate a ∈ Γ ∧
      (B.instantiate b).neg ∈ Γ) []
  | 3 => do
    let I ← AxiomInstance.decode p
    test (I.WellScoped ∧ I.formula.neg ∈ Γ) []
  | 4 => some [⟨p, n + 1, Γ.map Formula.lift⟩]
  | 5 => do
    let A ← Formula.decode a
    let B ← Formula.decode b
    test (A.conj B ∈ Γ) [⟨q, n, A :: B :: Γ⟩]
  | 6 => do
    let A ← Formula.decode a
    let B ← Formula.decode b
    test ((A.conj B).neg ∈ Γ)
      [⟨(unpair q).1, n, A.neg :: Γ⟩, ⟨(unpair q).2, n, B.neg :: Γ⟩]
  | 7 => do
    let A ← Formula.decode a
    test (A.ex ∈ Γ) [⟨r, n + 1, A :: Γ.map Formula.lift⟩]
  | 8 => do
    let A ← Formula.decode a
    test (b < n ∧ A.ex.neg ∈ Γ) [⟨q, n, (A.instantiate b).neg :: Γ⟩]
  | 9 => do
    let A ← Formula.decode a
    test (A.neg.neg ∈ Γ) [⟨r, n, A :: Γ⟩]
  | 10 => do
    let A ← Formula.decode a
    test (A.Scoped n) [⟨b, n, A :: Γ⟩, ⟨q, n, A.neg :: Γ⟩]
  | _ => none

def expand (f : Frame) : Option (List Frame) :=
  match f.code with
  | 0 => none
  | m + 1 => expandAt f.vars f.ctx (unpair m).1 (unpair m).2

variable {n p : Nat} {Γ : Context} {f : Frame} {children : List Frame}

theorem expand_node (n tag p : Nat) (Γ : Context) :
    expand ⟨node tag p, n, Γ⟩ = expandAt n Γ tag p := by
  simp [expand, node]

private theorem sum_fields (p : Nat) : (unpair p).1 + (unpair p).2 ≤ p := by
  simpa only [Coding.pair_unpair] using Coding.sum_le_pair (unpair p).1 (unpair p).2

/-- The bound holds even for a malformed child script. A successful local step
with valid children reconstructs a script of exactly the input code. -/
private theorem expandAt_spec {tag : Nat} (ok : expandAt n Γ tag p = some children) :
    weight children ≤ p ∧ (All children → Valid ⟨node tag p, n, Γ⟩) := by
  have r := sum_fields p
  have q := sum_fields (unpair p).2
  have last := sum_fields (unpair (unpair p).2).2
  rcases tag with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (t)))))))))))
  all_goals
    simp only [expandAt, bind, Option.bind_eq_some_iff, Formula.decode_some,
      AxiomInstance.decode_some, test_eq, Option.some.injEq] at ok
  · obtain ⟨A, ha, h, rfl⟩ := ok
    exact ⟨Nat.zero_le _, fun _ ↦
      ⟨.clash A, by simp [Script.code, ha], by simpa [Script.check] using h⟩⟩
  · obtain ⟨h, rfl⟩ := ok
    exact ⟨Nat.zero_le _, fun _ ↦ ⟨.refl p, rfl, by simpa [Script.check] using h⟩⟩
  · obtain ⟨B, hb, h, rfl⟩ := ok
    refine ⟨Nat.zero_le _, fun _ ↦ ⟨.replace (unpair p).1 (unpair (unpair p).2).1 B, ?_, ?_⟩⟩
    · simp [Script.code, hb]
    · simpa [Script.check] using h
  · obtain ⟨I, hi, h, rfl⟩ := ok
    exact ⟨Nat.zero_le _, fun _ ↦
      ⟨.ax I, by simp [Script.code, hi], by simpa [Script.check] using h⟩⟩
  · subst children
    refine ⟨by simp [weight], ?_⟩
    rintro ⟨⟨d, hd, valid⟩, _⟩
    exact ⟨.arbitrary d, by simp [Script.code, hd], valid⟩
  · obtain ⟨A, ha, B, hb, h, rfl⟩ := ok
    refine ⟨by simp only [weight]; omega, ?_⟩
    rintro ⟨⟨d, hd, valid⟩, _⟩
    refine ⟨.unpack A B d, ?_, ?_⟩
    · simp [Script.code, ha, hb, hd]
    · simp [Script.check, h, valid]
  · obtain ⟨A, ha, B, hb, h, rfl⟩ := ok
    refine ⟨by simp only [weight]; omega, ?_⟩
    rintro ⟨⟨l, hl, vl⟩, ⟨r, hr, vr⟩, _⟩
    refine ⟨.split A B l r, ?_, ?_⟩
    · simp [Script.code, ha, hb, hl, hr]
    · simp [Script.check, h, vl, vr]
  · obtain ⟨A, ha, h, rfl⟩ := ok
    refine ⟨by simp only [weight]; omega, ?_⟩
    rintro ⟨⟨d, hd, valid⟩, _⟩
    exact ⟨.witness A d, by simp [Script.code, ha, hd], by simp [Script.check, h, valid]⟩
  · obtain ⟨A, ha, h, rfl⟩ := ok
    refine ⟨by simp only [weight]; omega, ?_⟩
    rintro ⟨⟨d, hd, valid⟩, _⟩
    refine ⟨.instanceAt A (unpair (unpair p).2).1 d, ?_, ?_⟩
    · simp [Script.code, ha, hd]
    · simp [Script.check, h.1, h.2, valid]
  · obtain ⟨A, ha, h, rfl⟩ := ok
    refine ⟨by simp only [weight]; omega, ?_⟩
    rintro ⟨⟨d, hd, valid⟩, _⟩
    exact ⟨.doubleNeg A d, by simp [Script.code, ha, hd], by simp [Script.check, h, valid]⟩
  · obtain ⟨A, ha, h, rfl⟩ := ok
    refine ⟨by simp only [weight]; omega, ?_⟩
    rintro ⟨⟨l, hl, vl⟩, ⟨r, hr, vr⟩, _⟩
    exact ⟨.cut A l r, by simp [Script.code, ha, hl, hr], by simp [Script.check, h, vl, vr]⟩
  · contradiction

theorem expand_spec (ok : expand f = some children) :
    weight children < f.code ∧ (All children → Valid f) := by
  obtain ⟨p, n, Γ⟩ := f
  cases p with
  | zero => contradiction
  | succ m =>
    have reassemble : m + 1 = node (unpair m).1 (unpair m).2 := by simp [node]
    rw [reassemble, expand_node] at ok
    obtain ⟨bound, rebuild⟩ := expandAt_spec ok
    rw [reassemble]
    exact ⟨Nat.lt_of_le_of_lt bound (Coding.right_lt_node _ _), rebuild⟩

private theorem valid_code (d : Script) (ok : d.check n Γ = true) :
    Valid ⟨d.code, n, Γ⟩ := ⟨d, rfl, ok⟩

private theorem of_script (d : Script) (ok : d.check n Γ = true) :
    ∃ xs, expand ⟨d.code, n, Γ⟩ = some xs ∧ All xs := by
  cases d <;> simp only [Script.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  all_goals
    simp only [Script.code, expand_node, expandAt, Coding.unpair_pair, Formula.decode_code,
      AxiomInstance.decode_code, bind, Option.bind_some, test_eq, Option.some.injEq]
  case clash | refl | replace | ax => exact ⟨[], ⟨ok, rfl⟩, trivial⟩
  case arbitrary d => exact ⟨_, rfl, valid_code d ok, trivial⟩
  case unpack A B d => exact ⟨_, ⟨ok.1, rfl⟩, valid_code d ok.2, trivial⟩
  case split A B l r =>
    exact ⟨_, ⟨ok.1.1, rfl⟩, valid_code l ok.1.2, valid_code r ok.2, trivial⟩
  case witness A d => exact ⟨_, ⟨ok.1, rfl⟩, valid_code d ok.2, trivial⟩
  case instanceAt A i d => exact ⟨_, ⟨ok.1, rfl⟩, valid_code d ok.2, trivial⟩
  case doubleNeg A d => exact ⟨_, ⟨ok.1, rfl⟩, valid_code d ok.2, trivial⟩
  case cut A l r =>
    exact ⟨_, ⟨ok.1.1, rfl⟩, valid_code l ok.1.2, valid_code r ok.2, trivial⟩

theorem valid_iff : Valid f ↔ ∃ xs, expand f = some xs ∧ All xs := by
  constructor
  · obtain ⟨p, n, Γ⟩ := f
    rintro ⟨d, rfl, h⟩
    exact of_script d h
  · rintro ⟨xs, ok, h⟩
    exact (expand_spec ok).2 h

/-- Failure and the empty stack are absorbing states. -/
def step : Option (List Frame) → Option (List Frame)
  | none => none
  | some [] => some []
  | some (f :: rest) => (expand f).map (· ++ rest)

/-- Iterate the same step a fixed number of times. -/
def run : Nat → Option (List Frame) → Option (List Frame)
  | 0, stack => stack
  | m + 1, stack => run m (step stack)

theorem run_none (m : Nat) : run m none = none := by
  induction m with
  | zero => rfl
  | succ _ ih => exact ih

theorem run_empty (m : Nat) : run m (some []) = some [] := by
  induction m with
  | zero => rfl
  | succ _ ih => exact ih

theorem all_append (xs ys : List Frame) : All (xs ++ ys) ↔ All xs ∧ All ys := by
  induction xs with
  | nil => simp [All]
  | cons _ _ ih => simp [All, ih, and_assoc]

theorem weight_append (xs ys : List Frame) : weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons _ _ ih => simp [weight, ih, Nat.add_assoc]

/-- A sum of raw codes suffices. With no fuel left a nonempty stack must begin
with code zero, which cannot denote even a leaf. -/
theorem run_iff {m : Nat} {xs : List Frame} (bound : weight xs ≤ m) :
    run m (some xs) = some [] ↔ All xs := by
  induction m generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [run, All]
    | cons f rest =>
      have zero : f.code = 0 := by rw [weight] at bound; omega
      have bad : expand f = none := by simp [expand, zero]
      simp [run, All, valid_iff, bad]
  | succ m ih =>
    cases xs with
    | nil => simp [run_empty, All]
    | cons f rest =>
      rw [weight] at bound
      rw [run, step, All, valid_iff]
      cases ok : expand f with
      | none => simp [run_none]
      | some children =>
        have decrease := (expand_spec ok).1
        have smaller : weight (children ++ rest) ≤ m := by rw [weight_append]; omega
        simp [ih smaller, all_append]

/-- The initial obligation is the sole frame. -/
def accepts (p n : Nat) (Γ : Context) : Bool :=
  match run p (some [⟨p, n, Γ⟩]) with
  | some [] => true
  | _ => false

theorem accepts_iff :
    accepts p n Γ = true ↔ ∃ d : Script, d.code = p ∧ d.check n Γ = true := by
  have done : accepts p n Γ = true ↔ run p (some [⟨p, n, Γ⟩]) = some [] := by
    unfold accepts
    cases run p (some [⟨p, n, Γ⟩]) with
    | none => simp
    | some l => cases l <;> simp
  rw [done, run_iff (by simp [weight])]
  simp only [All, Valid, and_true]

/-- The conclusion is decoded independently. In particular an open formula
does not become a theorem by passing the script test. -/
def proves (p a : Nat) : Bool :=
  match Formula.decode a with
  | none => false
  | some A => decide (A.Scoped 0) && accepts p 0 [A.neg]

theorem proves_eq (p a : Nat) : proves p a = PrfZF p a := by
  apply Bool.eq_iff_iff.mpr
  rw [prfZF_iff]
  unfold proves
  cases ha : Formula.decode a with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, A, _, h, _⟩
    rw [Formula.decode_some.mpr h] at ha
    contradiction
  | some A =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, accepts_iff]
    constructor
    · rintro ⟨scope, d, hd, valid⟩
      exact ⟨d, A, hd, Formula.decode_some.mp ha, by simp [Script.proves, scope, valid]⟩
    · rintro ⟨d, B, hd, hb, ok⟩
      cases Option.some.inj (ha.symm.trans (Formula.decode_some.mpr hb))
      simp only [Script.proves, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ⟨ok.1, d, hd, ok.2⟩

theorem contradiction_eq (p : Nat) : accepts p 0 [] = ContradictionZF p := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff, contradictionZF_iff]
  rfl

end TimeTravelZF.ZF.ScriptStack
