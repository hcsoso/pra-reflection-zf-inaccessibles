import TimeTravelZF.CounterSearchDecision
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
namespace Bounded
open Graph.Trace
variable {m : Nat} {i j : Term n}

namespace Parameters
variable {k : Nat} {h : Term n} {δ : Signed.Formula}

/-- Slot zero is reserved for the candidate. The original parameters
begin at slot one and stay there during the search. -/
def record (g : Term n) : Nat → List (Term n) → Formula n
  | _, [] => .eq .zero .zero
  | k, x :: xs => .conj (present g (Numerals.result x (.numeral k))) (record g (k+1) xs)

theorem free (g : Term n) (k : Nat) (xs : List (Term n)) : QuantifierFree (record g k xs) := by
  induction xs generalizing k with
  | nil => exact .eq _ _
  | cons x xs ih => exact .conj (.eq _ _) (ih _)

theorem substRecord (σ : Fin n → Term m) (g : Term n) (k : Nat) (xs : List (Term n)) :
    (record g k xs).subst σ = record (g.subst σ) k (xs.map (Term.subst σ)) := by
  induction xs generalizing k with
  | nil => simp only [record,Formula.subst,Term.subst_zero,List.map_nil]
  | cons x xs ih =>
    simp only [record,Formula.subst,present,Term.subst_binary,Term.subst_one,Conflict.subResult,
      Numerals.substLit,List.map_cons,ih]

def Listed (g : Term n) (k : Nat) (xs : List (Term n)) (Δ : List (Formula n)) :=
  ∀ j x, xs[j]? = some x → Proof Δ (present g (Numerals.result x (.numeral (k+j))))

def pack : (xs : List (Term n)) → (k : Nat) → Listed g k xs Δ → Proof Δ (record g k xs)
  | [], _, _ => .refl _
  | x :: xs, k, f => by
    refine .conjIntro (f 0 x rfl) (pack xs (k+1) ?_)
    intro j y e
    rw [show k+1+j = k+(j+1) by omega]
    exact f (j+1) y e

def unpack : (xs : List (Term n)) → (k : Nat) → Proof Δ (record g k xs) → Listed g k xs Δ
  | [], _, _, j, x, e => by simp at e
  | y :: xs, k, a, 0, x, e => by
    have eq : y = x := Option.some.inj e
    subst x
    exact .conjLeft a
  | y :: xs, k, a, j+1, x, e => by
    rw [show k+(j+1) = k+1+j by omega]
    exact unpack xs (k+1) (.conjRight a) j x e

def move (f : ∀ a, Proof Δ (present g a) → Proof Δ (present h a))
    (r : Proof Δ (record g k xs)) : Proof Δ (record h k xs) :=
  pack xs k (fun j x e => f _ (unpack xs k r j x e))

def values (r : Proof Δ (record g 1 xs)) (a : Proof Δ (present g (Numerals.num i))) :
    Numerals.Values Δ g (i :: xs) := by
  intro j x e
  cases j with
  | zero =>
    have eq : i = x := Option.some.inj e
    subst x
    exact memTransport (.refl _) (Numerals.resultZero _).symmEq a
  | succ j =>
    have u := unpack xs 1 r j x e
    rw [Nat.add_comm] at u
    exact u

def cover (size : Proof Δ (Internal.lower d (.numeral k))) :
    Clauses.Covers Δ d k Term.numeral :=
  fun j e => extendBound size (ZFReduction.numeralCover k j e)

theorem subMatrix (τ : Fin n → Term m) (k : Nat) (δ : Signed.Formula) :
    (matrixCode k δ).subst τ = matrixCode k δ := by
  unfold matrixCode
  rw [Numerals.substShape]
  exact congrArg (fun v => Rename.shapeTerm 0 v (ZF.Omega.translate k δ)) (Conflict.litSlots τ)

theorem subOmega (τ : Fin n → Term m) (k : Nat) :
    (Numerals.omegaAt k).subst τ = Numerals.omegaAt k := by
  unfold Numerals.omegaAt
  rw [Numerals.substShape]
  exact congrArg (fun v => Rename.shapeTerm 0 v (ZF.Omega.leastInductive 0))
    (funext (fun j => Numerals.substLit τ (j+k)))

end Parameters
end Bounded
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
