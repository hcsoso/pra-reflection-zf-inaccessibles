import TimeTravelZF.CounterMeaning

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
variable {B : Pattern} {m i j : Nat}

def value (a : Signed.Term) := Pattern.ofZF (ZF.Omega.value 1 0 a)

theorem renameValue (a : Signed.Term) (σ : Nat → Nat) (k j r : Nat)
    (e : ∀ i, σ (i+k) = i+j) :
    (Pattern.ofZF (ZF.Omega.value k r a)).rename σ =
      Pattern.ofZF (ZF.Omega.value j (σ r) a) := by
  induction a generalizing σ k j r with
  | var i => simp only [ZF.Omega.value,Pattern.ofZF,Pattern.rename,e]
  | zero => rfl
  | succ a ih =>
    have h := ih (ZF.up σ) (k+1) (j+1) 0 (fun i => by
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact congrArg Nat.succ (e i))
    simp only [ZF.Omega.value,Pattern.ofZF,Pattern.rename,h]
    rfl
  | add a b ia ib | mul a b ia ib =>
    have e' : ∀ i, ZF.up (ZF.up σ) (i+(k+2)) = i+(j+2) := fun i => by
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact congrArg (fun t => t+2) (e i)
    have ha := ia _ _ _ 1 e'
    have hb := ib _ _ _ 0 e'
    simp only [ZF.Omega.value,Pattern.ofZF,Pattern.rename,ha,hb]
    rfl

theorem shiftedValue (a : Signed.Term) (k j : Nat) :
    atSlot (value a) k j = Pattern.ofZF (ZF.Omega.value k j a) :=
  renameValue a (shift k j) 1 k 0 (fun _ => rfl)

theorem nextValue (a : Signed.Term) : step (value a) = value a.succ := by
  rw [step,shiftedValue]
  rfl

theorem fitsValue (a : Signed.Term) (h : a.arity ≤ m) : (value a).width ≤ m+2 := by
  rw [value,Pattern.ofZF_width]
  exact ZF.Omega.scoped_value _ (by omega) (by omega)

def moveUp (ha : A.width ≤ xs.length+2) (hb : B.width ≤ xs.length+2)
    (c : Task xs ρ [failure A B]) : Task xs ρ [failure (step A) (step B)] :=
  Task.cutAt (A := failure A B) (by simp only [failure,Pattern.width]; omega)
    (c.weaken (by simp [List.cons_subset])) (Task.fixed (monotone A B))

def successorCode (p : Term n) :
    Proof Δ (.eq (Pattern.code (resultAt p) (Rename.extend Term.numeral) (step output))
      (Pattern.code (resultAt (.unary .succ p)) (Rename.extend Term.numeral) output)) :=
  (Conflict.succResult p .zero).symmEq

theorem static (p q : Term n) (a : Signed.Term) :
    Pattern.code (resultAt p) (Rename.extend Term.numeral) (step (value a)) =
      Pattern.code (resultAt q) (Rename.extend Term.numeral) (value a.succ) := by
  rw [nextValue,value,Pattern.quoted,Pattern.quoted]

def next {a : Signed.Term} (ok : a.arity ≤ xs.length) (h : Meaning xs (value a) p) :
    Meaning xs (value a.succ) (.unary .succ p) where
  width := fitsValue _ ok
  sound := replaceOne (moveUp h.width (by simp only [output,Pattern.width]; omega) h.sound)
    (by
      intro Δ
      apply failEq
      · rw [static p (.unary .succ p) a]; exact .refl _
      · exact successorCode p)
  complete := replaceOne (moveUp (by simp only [output,Pattern.width]; omega) h.width h.complete)
    (by
      intro Δ
      apply failEq
      · exact successorCode p
      · rw [static p (.unary .succ p) a]; exact .refl _)

def unary : Signed.Term → Bool
  | .zero | .var _ => true
  | .succ a => unary a
  | .add _ _ | .mul _ _ => false

def evaluate (xs : List (Term n)) : (a : Signed.Term) → unary a = true → a.arity ≤ xs.length →
    Meaning xs (value a) (NumberTerms.expr xs a)
  | .zero, _, _ => zero xs
  | .var i, _, hi => by
    have ok : i < xs.length := hi
    exact variableMeaning (i := i) (by simp [NumberTerms.expr,List.getD,List.getElem?_eq_getElem ok])
  | .succ a, h, ok => next (a := a) ok (evaluate xs a h ok)
  | .add _ _, h, _ | .mul _ _, h, _ => by contradiction

end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
