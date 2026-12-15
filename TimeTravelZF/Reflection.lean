import TimeTravelZF.ArithmeticCodes
import TimeTravelZF.Maximality
import TimeTravelZF.SetCodes

/-!
# The reflection instance and its final object deduction

The numerical predicate below checks a ZF proof of the actual closed membership
sentence for the given arithmetic formula and numeral. A PRA representation of
that predicate needs primitive recursive programs and their verification. The
object deduction is parametric in those programs and the two progress proofs.
-/

set_option autoImplicit false

namespace TimeTravelZF

namespace ZF

/-- Translate a valid arithmetic code, reserving zero for invalid inputs. -/
def conclusionCode (e n : Nat) : Nat :=
  match Signed.Formula.decode e with
  | none => 0
  | some a => if a.arity ≤ 1 then (Omega.sentence a [n]).code else 0

theorem conclusionCode_eq (a : Signed.Formula) (scope : a.arity ≤ 1) (n : Nat) :
    conclusionCode a.code n = (Omega.sentence a [n]).code := by
  simp [conclusionCode, scope]

/-- Every code accepted against this one-variable instance is a genuine proof
script for the translated sentence. -/
theorem accepts_instance (a : Signed.Formula) (scope : a.arity ≤ 1) (n p : Nat) :
    PrfZF p (conclusionCode a.code n) = true ↔
      ∃ d : Script, d.code = p ∧ d.proves (Omega.sentence a [n]) = true := by
  rw [conclusionCode_eq a scope, prfZF_iff]
  constructor
  · rintro ⟨d, b, hp, he, checked⟩
    have eq := Formula.decode_some.mpr he
    rw [Formula.decode_code, Option.some.injEq] at eq
    exact ⟨d, hp, eq.symm ▸ checked⟩
  · rintro ⟨d, hp, checked⟩
    exact ⟨d, _, hp, rfl, checked⟩

/-- The external formulation is used to check the specification of an object formula. -/
def ReflZF (a : Signed.Formula) : Prop :=
  ∀ n p, PrfZF p (Omega.sentence a [n]).code = true → a.Holds [n]

theorem refl_iff_scripts (a : Signed.Formula) (scope : a.arity ≤ 1) :
    ReflZF a ↔ ∀ n (d : Script), d.proves (Omega.sentence a [n]) = true → a.Holds [n] := by
  constructor
  · intro allProofs n d h
    exact allProofs n d.code (by simpa only [prfZF_code] using h)
  · intro allScripts n p h
    rw [← conclusionCode_eq a scope n] at h
    obtain ⟨d, _, checked⟩ := (accepts_instance a scope n p).mp h
    exact allScripts n d checked

end ZF

namespace Arithmetic
open PRLogic HistoryInduction Stopping

namespace PRLogic.Term

def numeral {n : Nat} : Nat → Term n
  | 0 => .zero
  | j + 1 => .unary .succ (numeral j)

theorem eval_numeral {n : Nat} (ρ : Fin n → Nat) (j : Nat) :
    (numeral j).eval ρ = j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ ih

end PRLogic.Term

namespace Reflection

/-- Arithmetic function symbols still to be implemented for these specific codes. -/
structure Symbols where
  proofTest : Program 2
  conclusion : Program 2

structure Represents (s : Symbols) : Prop where
  test : ∀ p c, s.proofTest.eval (two p c) = 1 ↔ ZF.PrfZF p c = true
  translation : ∀ e n, s.conclusion.eval (two e n) = ZF.conclusionCode e n

/-- Inside the two quantifiers, slot zero is the proof code and slot one the parameter. -/
def checked (s : Symbols) (a : Signed.Formula) : Formula 2 :=
  .eq (.binary s.proofTest (.var 0) (.binary s.conclusion (.numeral a.code) (.var 1))) .one

def asserted (a : Signed.Formula) : Formula 2 := NumberTerms.formula [.var 1] a

def instanceFor (s : Symbols) (a : Signed.Formula) : Formula 0 :=
  .all (.all (.imp (checked s a) (asserted a)))

/-- The formula really quantifies over the supplied parameter and proof code.
This test does not use soundness or consistency of ZF. -/
theorem specification (s : Symbols) (rep : Represents s) (a : Signed.Formula)
    (scope : a.arity ≤ 1) :
    (instanceFor s a).Holds Fin.elim0 ↔ ZF.ReflZF a := by
  unfold instanceFor ZF.ReflZF
  simp only [Formula.Holds, checked, asserted, NumberTerms.eval_formula,
    Term.eval_binary, Term.eval_numeral, rep.translation, ZF.conclusionCode_eq a scope]
  change (∀ n p, s.proofTest.eval (two p (ZF.Omega.sentence a [n]).code) = 1 →
    a.Holds [n]) ↔ _
  simp only [rep.test]

/-- The two outstanding U derivations for a given projected family. They are
proof objects in the context of the alleged proof and a denial of its conclusion. -/
structure LocalProofs (g : Language) (s : Symbols) (a : Signed.Formula) (F : Family 2) where
  initial : Proof g [(asserted a).neg, checked s a] (nonempty g F)
  advance : Proof g [(asserted a).neg, checked s a] (progressive g F)

/-- Discharge the purported counterexample and close both variables. -/
def derive {g : Language} {s : Symbols} {a : Signed.Formula} {F : Family 2}
    (h : LocalProofs g s a F) : Proof g [] (instanceFor s a) :=
  .allIntro (.allIntro (HistoryInduction.reflect g F h.initial h.advance))

end Reflection
end Arithmetic
end TimeTravelZF
