import TimeTravelZF.OmegaGraphs
import TimeTravelZF.Signed

/-!
# From arithmetic to the language of ZF

To translate a term, ask for a specified set to be its value. Each intermediate
value uses a fresh existential variable. The offset counts these new variables and
keeps them distinct from the arithmetic inputs. A formula starts at offset zero.
The slot reserved for the least inductive set moves whenever a quantifier is opened.

The numeral parameters are supplied in de Bruijn order. They are bound from the
inside out, so the first parameter really is variable zero in the matrix.
-/

set_option autoImplicit false

namespace TimeTravelZF

namespace Signed

def Term.arity : Term → Nat
  | .var i => i + 1
  | .zero => 0
  | .succ a => a.arity
  | .add a b | .mul a b => max a.arity b.arity

def Atom.arity : Atom → Nat
  | .eq a b | .lt a b => max a.arity b.arity

def Formula.arity : Formula → Nat
  | .atom d => d.arity
  | .neg a => a.arity
  | .conj a b => max a.arity b.arity
  | .ex a => a.arity - 1

end Signed

namespace ZF.Omega

open Formula

def value (offset result : Nat) : Signed.Term → Formula
  | .var i => .eq result (i + offset)
  | .zero => zero result
  | .succ t => .ex (.conj (value (offset + 1) 0 t) (successor 0 (result + 1)))
  | .add a b => .ex (.ex (.conj (value (offset + 2) 1 a)
      (.conj (value (offset + 2) 0 b) (add 1 0 (result + 2)))))
  | .mul a b => .ex (.ex (.conj (value (offset + 2) 1 a)
      (.conj (value (offset + 2) 0 b) (mul 1 0 (result + 2)))))

def atom : Signed.Atom → Formula
  | .eq a b => .ex (.ex (.conj (value 2 1 a) (.conj (value 2 0 b) (.eq 1 0))))
  | .lt a b => .ex (.ex (.conj (value 2 1 a) (.conj (value 2 0 b) (.mem 1 0))))

def translate (w : Nat) : Signed.Formula → Formula
  | .atom d => atom d
  | .neg a => .neg (translate w a)
  | .conj a b => .conj (translate w a) (translate w b)
  | .ex a => .ex (.conj (.mem 0 (w + 1)) (translate (w + 1) a))

def numeral (n : Nat) : Formula :=
  match n with
  | 0 => zero 0
  | m + 1 => .ex (.conj (numeral m) (successor 0 1))

def specialize : List Nat → Formula → Formula
  | [], b => b
  | x :: xs, b => specialize xs (.ex (.conj (numeral x) b))

/-- The pure membership sentence A^ω with a tuple of numeral parameters. -/
def sentence (A : Signed.Formula) (xs : List Nat) : Formula :=
  .ex (.conj (leastInductive 0) (specialize xs (translate xs.length A)))

theorem scoped_value (t : Signed.Term) {n k z : Nat} (hz : z < n) (ht : t.arity + k ≤ n) :
    Scoped n (value k z t) := by
  induction t generalizing n k z with
  | var i =>
    simp only [Signed.Term.arity] at ht
    simp only [value, scoped_eq]
    omega
  | zero => exact scoped_zero hz
  | succ t ih =>
    simp only [value, scoped_ex, scoped_conj]
    exact ⟨ih (by omega) (by change t.arity + k ≤ n at ht; omega),
      scoped_successor (by omega) (by omega)⟩
  | add a b ia ib =>
    simp only [Signed.Term.arity] at ht
    simp only [value, scoped_ex, scoped_conj]
    exact ⟨ia (by omega) (by omega), ib (by omega) (by omega),
      scoped_add (by omega) (by omega) (by omega)⟩
  | mul a b ia ib =>
    simp only [Signed.Term.arity] at ht
    simp only [value, scoped_ex, scoped_conj]
    exact ⟨ia (by omega) (by omega), ib (by omega) (by omega),
      scoped_mul (by omega) (by omega) (by omega)⟩

theorem scoped_atom (d : Signed.Atom) {n : Nat} (h : d.arity ≤ n) : Scoped n (atom d) := by
  cases d <;> simp only [Signed.Atom.arity] at h <;>
    simp only [atom, scoped_ex, scoped_conj, scoped_eq, scoped_mem] <;>
    exact ⟨scoped_value _ (by omega) (by omega), scoped_value _ (by omega) (by omega),
      by omega, by omega⟩

theorem scoped_translate (A : Signed.Formula) {w : Nat} (h : A.arity ≤ w) :
    Scoped (w + 1) (translate w A) := by
  induction A generalizing w with
  | atom d => exact scoped_atom d (Nat.le.step h)
  | neg a ih => exact ih h
  | conj a b ia ib =>
    simp only [Signed.Formula.arity, Nat.max_le] at h
    exact (scoped_conj _ _ _).mpr ⟨ia h.1, ib h.2⟩
  | ex a ih =>
    simp only [Signed.Formula.arity] at h
    simp only [translate, scoped_ex, scoped_conj, scoped_mem]
    exact ⟨⟨by omega, by omega⟩, ih (by omega)⟩

theorem scoped_numeral (x : Nat) : Scoped 1 (numeral x) := by
  induction x with
  | zero => exact scoped_zero (by decide)
  | succ x ih =>
    simp only [numeral, scoped_ex, scoped_conj]
    exact ⟨scoped_mono ih (by decide), scoped_successor (by decide) (by decide)⟩

theorem scoped_specialize (xs : List Nat) (b : Formula) (h : Scoped (xs.length + 1) b) :
    Scoped 1 (specialize xs b) := by
  induction xs generalizing b with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    simp only [scoped_ex, scoped_conj]
    exact ⟨scoped_mono (scoped_numeral x) (by omega), h⟩

theorem scoped_sentence (A : Signed.Formula) (xs : List Nat) (h : A.arity ≤ xs.length) :
    Scoped 0 (sentence A xs) := by
  simp only [sentence, scoped_ex, scoped_conj]
  exact ⟨scoped_leastInductive (by decide), scoped_specialize xs _ (scoped_translate A h)⟩

end ZF.Omega
end TimeTravelZF
