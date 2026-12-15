import TimeTravelZF.SetAxioms

/-!
# The arithmetic graphs on the von Neumann naturals

The input indices of addition and multiplication are intended to denote members of ω.
The formulas use a finite graph indexed by the second input and its members. The graph
stores Kuratowski pairs, and every entry has a unique value. We check both scope and
the interpretation of the de Bruijn indices for an arbitrary membership relation.
-/

set_option autoImplicit false

namespace TimeTravelZF.ZF.Omega

open Formula

universe u

def zero (x : Nat) : Formula := all (.neg (.mem 0 (x + 1)))

def successor (x y : Nat) : Formula :=
  all ((mem 0 (y + 1)).iff ((mem 0 (x + 1)).disj (eq 0 (x + 1))))

def inductiveSet (w : Nat) : Formula :=
  .conj (ex (.conj (mem 0 (w + 1)) (zero 0)))
    (all ((mem 0 (w + 1)).imp (ex (.conj (mem 0 (w + 2)) (successor 1 0)))))

def leastInductive (w : Nat) : Formula :=
  .conj (inductiveSet w)
    (all ((inductiveSet 0).imp (all ((mem 0 (w + 2)).imp (mem 0 1)))))

def pair (a b p : Nat) : Formula :=
  all ((mem 0 (p + 1)).iff ((eq 0 (a + 1)).disj (eq 0 (b + 1))))

/-- In the body the two inner sets are at slots 1 and 0. -/
def ordered (i v p : Nat) : Formula :=
  ex (ex (.conj (pair (i + 2) (i + 2) 1)
    (.conj (pair (i + 2) (v + 2) 0) (pair 1 0 (p + 2)))))

def entry (f i v : Nat) : Formula :=
  ex (.conj (mem 0 (f + 1)) (ordered (i + 1) (v + 1) 0))

private def index (i y : Nat) : Formula := (mem i y).disj (eq i y)

/-- No extraneous graph members are allowed. The contexts for the two tests are
`[value, index, pair, outer]` and `[competitor, value, index, outer]`. -/
def graph (f y : Nat) : Formula :=
  let pairs := all ((mem 0 (f + 1)).imp (ex (ex (.conj (index 1 (y + 3)) (ordered 1 0 2)))))
  let functional := all ((index 0 (y + 1)).imp (ex (.conj (entry (f + 2) 1 0)
    (all ((entry (f + 3) 2 0).imp (eq 0 1))))))
  .conj pairs functional

/-- The start test uses `[v, i, f, outer]` with empty index `i`. The step test uses
`[u, j, v, i, f, outer]` with successor index `j` and new value `u`. -/
def trace (y z : Nat) (start step : Formula) : Formula :=
  let base := ex (ex (.conj (zero 1) (.conj (entry 2 1 0) start)))
  let next := all (all ((mem 1 (y + 3)).imp ((entry 2 1 0).imp
    (ex (ex (.conj (successor 3 1) (.conj (entry 4 1 0) step)))))))
  ex (.conj (graph 0 (y + 1)) (.conj base (.conj (entry 0 (y + 1) (z + 1)) next)))

def add (x y z : Nat) : Formula :=
  trace y z (eq 0 (x + 3)) (successor 2 0)

def mul (x y z : Nat) : Formula :=
  trace y z (zero 0) (add 2 (x + 5) 0)

section Scope

variable {n w x y z : Nat}

theorem scoped_zero (hx : x < n) : Scoped n (zero x) := by simp [zero, hx]

theorem scoped_successor (hx : x < n) (hy : y < n) : Scoped n (successor x y) := by
  simp [successor, hx, hy]

theorem scoped_leastInductive (hw : w < n) : Scoped n (leastInductive w) := by
  simp [leastInductive, inductiveSet, zero, successor, hw] <;> omega

private theorem scoped_graph (f y n : Nat) : Scoped n (graph f y) ↔ f < n ∧ y < n := by
  simp [graph, index, entry, ordered, pair] <;> omega

theorem scoped_trace {base next : Formula} (hy : y < n) (hz : z < n)
    (hb : Scoped (n + 3) base) (hs : Scoped (n + 5) next) :
    Scoped n (trace y z base next) := by
  simp [trace, scoped_graph, entry, ordered, pair, zero, successor, hy, hz, hb, hs] <;> omega

theorem scoped_add (hx : x < n) (hy : y < n) (hz : z < n) : Scoped n (add x y z) := by
  apply scoped_trace hy hz
  · simp [hx]
  · apply scoped_successor <;> omega

theorem scoped_mul (hx : x < n) (hy : y < n) (hz : z < n) : Scoped n (mul x y z) := by
  apply scoped_trace hy hz
  · apply scoped_zero; omega
  · apply scoped_add <;> omega

end Scope

section Semantics

variable {α : Type u} (R : α → α → Prop)

def Zero (a : α) : Prop := ∀ u, ¬ R u a

def Successor (a b : α) : Prop := ∀ u, R u b ↔ R u a ∨ u = a

def InductiveSet (w : α) : Prop :=
  (∃ a, R a w ∧ Zero R a) ∧ ∀ a, R a w → ∃ b, R b w ∧ Successor R a b

def LeastInductive (w : α) : Prop :=
  InductiveSet R w ∧ ∀ v, InductiveSet R v → ∀ a, R a w → R a v

def Pair (a b p : α) : Prop := ∀ u, R u p ↔ u = a ∨ u = b

def Ordered (i v p : α) : Prop :=
  ∃ s t, Pair R i i s ∧ Pair R i v t ∧ Pair R s t p

def Entry (f i v : α) : Prop := ∃ p, R p f ∧ Ordered R i v p

def Graph (f y : α) : Prop :=
  (∀ p, R p f → ∃ i v, (R i y ∨ i = y) ∧ Ordered R i v p) ∧
  ∀ i, R i y ∨ i = y → ∃ v, Entry R f i v ∧ ∀ u, Entry R f i u → u = v

def Trace (y z : α) (start : α → Prop) (step : α → α → Prop) : Prop :=
  ∃ f, Graph R f y ∧
    (∃ i v, Zero R i ∧ Entry R f i v ∧ start v) ∧
    Entry R f y z ∧
    ∀ i v, R i y → Entry R f i v →
      ∃ j u, Successor R i j ∧ Entry R f j u ∧ step v u

def Add (x y z : α) : Prop := Trace R y z (fun v ↦ v = x) (Successor R)

def Mul (x y z : α) : Prop := Trace R y z (Zero R) (fun v u ↦ Add R v x u)

variable (ρ : Nat → α)

theorem holds_zero (x : Nat) : Holds R ρ (zero x) ↔ Zero R (ρ x) := by
  simp only [zero, holds_all, Holds, push_zero, push_succ, Zero]

theorem holds_successor (x y : Nat) :
    Holds R ρ (successor x y) ↔ Successor R (ρ x) (ρ y) := by
  simp only [successor, holds_all, holds_iff, holds_disj, Holds, push_zero, push_succ, Successor]

theorem holds_inductiveSet (w : Nat) : Holds R ρ (inductiveSet w) ↔ InductiveSet R (ρ w) := by
  simp only [inductiveSet, holds_all, holds_imp, Holds, holds_zero, holds_successor,
    push_zero, push_succ, InductiveSet]

theorem holds_leastInductive (w : Nat) :
    Holds R ρ (leastInductive w) ↔ LeastInductive R (ρ w) := by
  simp only [leastInductive, holds_all, holds_imp, Holds, holds_inductiveSet, push_zero,
    push_succ, LeastInductive]

theorem holds_pair (a b p : Nat) : Holds R ρ (pair a b p) ↔ Pair R (ρ a) (ρ b) (ρ p) := by
  simp only [pair, holds_all, holds_iff, holds_disj, Holds, push_zero, push_succ, Pair]

theorem holds_ordered (i v p : Nat) :
    Holds R ρ (ordered i v p) ↔ Ordered R (ρ i) (ρ v) (ρ p) := by
  simp only [ordered, Holds, holds_pair, push_zero, push_succ, Ordered]

theorem holds_entry (f i v : Nat) : Holds R ρ (entry f i v) ↔ Entry R (ρ f) (ρ i) (ρ v) := by
  simp only [entry, Holds, holds_ordered, push_zero, push_succ, Entry]

theorem holds_graph (f y : Nat) : Holds R ρ (graph f y) ↔ Graph R (ρ f) (ρ y) := by
  simp only [graph, index, holds_all, holds_imp, holds_disj, Holds, holds_entry, holds_ordered,
    push_zero, push_succ, Graph]

theorem holds_trace (y z : Nat) (base next : Formula) (start : α → Prop) (step : α → α → Prop)
    (hb : ∀ f i v, Holds R (push v (push i (push f ρ))) base ↔ start v)
    (hs : ∀ f i v j u, Holds R (push u (push j (push v (push i (push f ρ))))) next ↔ step v u) :
    Holds R ρ (trace y z base next) ↔ Trace R (ρ y) (ρ z) start step := by
  simp only [trace, holds_all, holds_imp, Holds, holds_graph, holds_zero, holds_entry,
    holds_successor, push_zero, push_succ, hb, hs, Trace]

theorem holds_add (x y z : Nat) : Holds R ρ (add x y z) ↔ Add R (ρ x) (ρ y) (ρ z) := by
  exact holds_trace R ρ y z _ _ _ _ (fun _ _ _ ↦ Iff.rfl)
    (fun _ _ _ _ _ ↦ holds_successor R _ 2 0)

theorem holds_mul (x y z : Nat) : Holds R ρ (mul x y z) ↔ Mul R (ρ x) (ρ y) (ρ z) := by
  exact holds_trace R ρ y z _ _ _ _ (fun _ _ _ ↦ holds_zero R _ 0)
    (fun _ _ _ _ _ ↦ holds_add R _ 2 (x + 5) 0)

end Semantics

end TimeTravelZF.ZF.Omega
