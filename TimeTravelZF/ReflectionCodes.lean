import TimeTravelZF.Checker
import TimeTravelZF.ClosedProof
import TimeTravelZF.NumeralProgram
import TimeTravelZF.ValueProgram
import TimeTravelZF.FormulaProgram
import TimeTravelZF.Schemes
import TimeTravelZF.ProperProgram

/-!
# The two arithmetic symbols in the reflection sentence

The proof predicate uses the ZF script calculus. The conclusion function builds
the closed pure membership sentence with the specified numeral. Both programs
are fixed independently of the formula code. This identifies the target of
the uniform proof generator, without assuming that such a generator exists.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic
open Stopping

namespace Program

private def construct (test body : Program 1) (wrap : Program 2) : Program 2 :=
  let guardP := test.apply₁ (Program.proj (n := 2) 0)
  let matrix := body.apply₁ (Program.proj (n := 2) 0)
  let out := wrap.apply₂ matrix (.proj 1)
  ifLt guardP (constNat 2 1) (.zero 2)
    (ifLt guardP (constNat 2 2) out (.zero 2))

private theorem output_guard (i a : Nat) :
    (if i < 1 then 0 else if i < 2 then a else 0) = if i = 1 then a else 0 := by
  split <;> split <;> first | omega | split <;> omega

private theorem construct_eval (test body : Program 1) (wrap : Program 2)
    (ht : ∀ e, test.eval (Fin.cases e Fin.elim0) = 1 ↔ Signed.FormArith e = true)
    (hb : ∀ a : Signed.Formula, body.eval (Fin.cases a.code Fin.elim0) =
      (ZF.Omega.translate 1 a).code)
    (hw : ∀ (a : Signed.Formula) (n : Nat),
      wrap.eval (two (ZF.Omega.translate 1 a).code n) = (ZF.Omega.sentence a [n]).code)
    (e n : Nat) :
    (construct test body wrap).eval (two e n) = ZF.conclusionCode e n := by
  have zero : (Program.zero 2).eval (two e n) = 0 := rfl
  simp only [construct, eval_ifLt, app₁, app₂, project, first₂, last₂,
    eval_constNat, zero, output_guard, ht]
  by_cases ok : Signed.FormArith e = true
  · obtain ⟨A, rfl, scope⟩ := Signed.formArith_iff.mp ok
    rw [ite_eq_left ok, hb, hw, ZF.conclusionCode_eq A scope]
  · rw [ite_eq_right ok]
    unfold ZF.conclusionCode
    cases h : Signed.Formula.decode e with
    | none => rfl
    | some A =>
      have bad : ¬ A.arity ≤ 1 := fun le ↦
        ok (Signed.formArith_iff.mpr ⟨A, Signed.Formula.decode_some.mp h, le⟩)
      exact (ite_eq_right bad).symm

/-- A rejected arithmetic code has output zero. An accepted code retains
the numeral binder even when its matrix has no free variable. -/
def conclusionZF := construct validArith (ArithmeticTranslation.body valuePair) sentenceZF

theorem eval_conclusionZF (e n : Nat) :
    conclusionZF.eval (two e n) = ZF.conclusionCode e n :=
  construct_eval validArith (ArithmeticTranslation.body valuePair) sentenceZF eval_validArith
    (ArithmeticTranslation.eval_body valuePair eval_valuePair) eval_sentenceZF e n

end Program

namespace Reflection
open PRLogic

def zfSymbols : Symbols := ⟨.checkZF, .conclusionZF⟩

theorem zfRepresents : Represents zfSymbols :=
  ⟨Program.eval_checkZF, Program.eval_conclusionZF⟩

/-- There are no schematic proof predicates or translation functions left in
this instance. Its quantifiers range over the numeral and the proof code. -/
theorem zfSpecification (a : Signed.Formula) (scope : a.arity ≤ 1) :
    (instanceFor zfSymbols a).Holds Fin.elim0 ↔ ZF.ReflZF a :=
  specification zfSymbols zfRepresents a scope

private theorem checked_iff (s : Symbols) (h : Represents s)
    (a : Signed.Formula) (scope : a.arity ≤ 1) (n p : Nat) :
    (checked s a).Holds (two p n) ↔
      ∃ d : ZF.Script, d.code = p ∧ d.proves (ZF.Omega.sentence a [n]) = true := by
  simp only [checked, Formula.Holds, Term.eval_binary, Term.eval_numeral]
  change s.proofTest.eval (two p (s.conclusion.eval (two a.code n))) = 1 ↔ _
  rw [h.test, h.translation, ZF.accepts_instance a scope]

theorem zfChecked (a : Signed.Formula) (scope : a.arity ≤ 1) (n p : Nat) :
    (checked zfSymbols a).Holds (two p n) ↔
      ∃ d : ZF.Script, d.code = p ∧ d.proves (ZF.Omega.sentence a [n]) = true :=
  checked_iff zfSymbols zfRepresents a scope n p

/-- The ground premise used when a particular proof code and parameter are supplied. -/
def groundCheck (a : Signed.Formula) (n p : Nat) : Formula 0 :=
  (checked zfSymbols a).subst (fun i ↦ .numeral (two p n i))

theorem groundCheck_iff (a : Signed.Formula) (scope : a.arity ≤ 1) (n p : Nat) :
    (groundCheck a n p).Holds Fin.elim0 ↔
      ∃ d : ZF.Script, d.code = p ∧ d.proves (ZF.Omega.sentence a [n]) = true := by
  simp only [groundCheck, Formula.holds_subst, Term.eval_numeral]
  exact zfChecked a scope n p

def checkedNumerals (a : Signed.Formula) (scope : a.arity ≤ 1) (n : Nat) (d : ZF.Script)
    (ok : d.proves (ZF.Omega.sentence a [n]) = true) :
    PRA.Proof [] (groundCheck a n d.code) :=
  PRA.groundProof (A := groundCheck a n d.code) (.eq _ _)
    ((groundCheck_iff a scope n d.code).mpr ⟨d, rfl, ok⟩)

def rejectedNumerals (a : Signed.Formula) (scope : a.arity ≤ 1) (n p : Nat)
    (bad : ¬ ∃ d : ZF.Script, d.code = p ∧ d.proves (ZF.Omega.sentence a [n]) = true) :
    PRA.Proof [] (groundCheck a n p).neg :=
  PRA.groundRefutation (A := groundCheck a n p) (.eq _ _)
    (fun h ↦ bad ((groundCheck_iff a scope n p).mp h))

end Reflection

namespace HistoryInduction

/-- A legal-history program is the remaining symbol needed in the theory U. -/
def onHistories (legal : Program 2) : Language := ⟨legal, .properHistory⟩

theorem onHistories_iff {legal : Program 2} (hl : CodesLegal legal) {m : Nat}
    (F : Family m) (ρ : Fin m → Nat) :
    (instanceFor (onHistories legal) F).Holds ρ ↔
      MaximalityAt (Game.Legal (budget F ρ)) (propertyAt F ρ) :=
  instance_iff F ρ hl Program.eval_properHistory

end HistoryInduction
end TimeTravelZF.Arithmetic
