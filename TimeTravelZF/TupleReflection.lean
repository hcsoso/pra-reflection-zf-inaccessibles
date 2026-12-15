import TimeTravelZF.ReflectionCodes
import TimeTravelZF.Closure
import TimeTravelZF.TupleProgram

/-!
# Reflection with a finite tuple of number parameters

The innermost variable is the proof code. The remaining variables are the
parameters in de Bruijn order. The numeral for the first parameter must be
bound innermost in the set-theoretic translation. Appending a parameter
therefore adds a new outer binder to the already specialized matrix.
The empty tuple has a separate effect from inserting a dummy numeral.
-/

set_option autoImplicit false

namespace TimeTravelZF
open Coding

namespace ZF

def tupleConclusion (e : Nat) (xs : List Nat) : Nat :=
  match Signed.Formula.decode e with
  | none => 0
  | some a => if a.arity ≤ xs.length then (Omega.sentence a xs).code else 0

theorem tupleConclusion_eq (a : Signed.Formula) (xs : List Nat) (h : a.arity ≤ xs.length) :
    tupleConclusion a.code xs = (Omega.sentence a xs).code := by
  simp [tupleConclusion, h]

def ReflAt (k : Nat) (a : Signed.Formula) : Prop :=
  ∀ xs : List Nat, xs.length = k →
    ∀ p, PrfZF p (Omega.sentence a xs).code = true → a.Holds xs

theorem reflAt_one (a : Signed.Formula) : ReflAt 1 a ↔ ReflZF a := by
  constructor
  · intro h n
    exact h [n] rfl
  · intro h xs len
    obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp len
    exact h n

end ZF

namespace Arithmetic
open Stopping

namespace Program

private def tupleBuilder (arity len : Program 1) (body wrap : Program 2) : Program 2 :=
  let e : Program 2 := .proj 0
  let xs : Program 2 := .proj 1
  let width := arity.apply₁ e
  let k := len.apply₁ xs
  let out := wrap.apply₂ xs (body.apply₂ k e)
  ifZero.apply₃ width (constNat 2 0)
    (ifLt width (add.apply₂ k (constNat 2 2)) out (constNat 2 0))

private theorem output (e : Nat) (xs : List Nat) (r : Nat) (f : Signed.Formula → Nat)
    (valid : ∀ a, Signed.Formula.decode e = some a → r = f a) :
    (if Signed.Arity.f e = 0 then 0 else
       if Signed.Arity.f e < xs.length + 2 then r else 0) =
    match Signed.Formula.decode e with
    | none => 0
    | some a => if a.arity ≤ xs.length then f a else 0 := by
  cases h : Signed.Formula.decode e with
  | none => simp [Signed.Arity.f, h]
  | some a =>
    simp only [Signed.Arity.f, h, Nat.succ_ne_zero, ↓reduceIte, valid a h]
    split <;> split <;> first | rfl | omega

private theorem builder_eval (arity len : Program 1) (body wrap : Program 2)
    (ha : ∀ e, arity.eval (Fin.cases e Fin.elim0) = Signed.Arity.f e)
    (hl : ∀ xs, len.eval (Fin.cases (tupleCode xs) Fin.elim0) = xs.length)
    (hb : ∀ (k : Nat) (a : Signed.Formula),
      body.eval (two k a.code) = (ZF.Omega.translate k a).code)
    (hw : ∀ (a : Signed.Formula) (xs : List Nat),
      wrap.eval (two (tupleCode xs) (ZF.Omega.translate xs.length a).code) =
        (ZF.Omega.sentence a xs).code)
    (e : Nat) (xs : List Nat) :
    (tupleBuilder arity len body wrap).eval (two e (tupleCode xs)) =
      ZF.tupleConclusion e xs := by
  simp only [tupleBuilder, app₁, app₂, app₃, project, first₂, last₂, eval_constNat,
    eval_ifZero, eval_ifLt, eval_add, ha, hl]
  exact output e xs _ (fun a ↦ (ZF.Omega.sentence a xs).code) (by
    intro a good
    rw [← Signed.Formula.decode_some.mp good, hb, hw])

def conclusionAt : Program 2 :=
  tupleBuilder ArityProgram.formulaArity tupleLength
    (ArithmeticTranslation.bodyAt valuePair) wrapTuple

theorem eval_conclusionAt (e : Nat) (xs : List Nat) :
    conclusionAt.eval (two e (tupleCode xs)) = ZF.tupleConclusion e xs :=
  builder_eval ArityProgram.formulaArity tupleLength (ArithmeticTranslation.bodyAt valuePair)
    wrapTuple ArityProgram.eval_formula eval_tupleLength
    (ArithmeticTranslation.eval_bodyAt valuePair eval_valuePair)
    (fun a ys ↦ eval_wrapTuple (ZF.Omega.translate ys.length a) ys) e xs

theorem conclusionAt_total (e u : Nat) :
    ∃ xs, tupleCode xs = u ∧ conclusionAt.eval (two e u) = ZF.tupleConclusion e xs := by
  obtain ⟨xs, rfl⟩ := tupleCode_surjective u
  exact ⟨xs, rfl, eval_conclusionAt e xs⟩

theorem singleton_agrees (e n : Nat) :
    conclusionAt.eval (two e (tupleCode [n])) = conclusionZF.eval (two e n) := by
  rw [eval_conclusionAt, eval_conclusionZF]
  unfold ZF.tupleConclusion ZF.conclusionCode
  cases Signed.Formula.decode e <;> rfl

end Program

namespace Reflection
open PRLogic

variable {m : Nat}

private def packed : List (Term m) → Term m :=
  fun ts ↦ ts.foldl (fun b t ↦ .binary .nodeCode t b) .zero

private theorem packed_eval (ts : List (Term m)) (ρ : Fin m → Nat) :
    (packed ts).eval ρ = tupleCode (ts.map (Term.eval ρ)) := by
  have rev (us : List (Term m)) :
      (packed us.reverse).eval ρ = tupleCode (us.reverse.map (Term.eval ρ)) := by
    induction us with
    | nil => rfl
    | cons x xs ih =>
      have eq : packed (xs.reverse ++ [x]) = .binary .nodeCode x (packed xs.reverse) := by
        simp [packed, List.foldl_append]
      rw [List.reverse_cons, eq, Term.eval_binary, ih, Program.eval_nodeCode, List.map_append,
        List.map_singleton, tupleCode_snoc]
  simpa only [List.reverse_reverse] using rev ts.reverse

def variables (k : Nat) : List (Term (k+1)) :=
  List.ofFn (fun i : Fin k ↦ .var i.succ)

private theorem variables_eval (k p : Nat) (ρ : Fin k → Nat) :
    (variables k).map (Term.eval (Fin.cases p ρ)) = List.ofFn ρ := by
  rw [variables, List.map_ofFn]
  rfl

def premiseAt (k : Nat) (a : Signed.Formula) : Formula (k+1) :=
  .eq (.binary .checkZF (.var 0)
    (.binary .conclusionAt (.numeral a.code) (packed (variables k)))) .one

def matrixAt (k : Nat) (a : Signed.Formula) : Formula k :=
  .all (.imp (premiseAt k a) (NumberTerms.formula (variables k) a))

def instanceAt (k : Nat) (a : Signed.Formula) : Formula 0 :=
  Formula.close k (matrixAt k a)

private theorem matrix_iff (k : Nat) (a : Signed.Formula) (h : a.arity ≤ k)
    (ρ : Fin k → Nat) :
    (matrixAt k a).Holds ρ ↔ ∀ p,
      ZF.PrfZF p (ZF.Omega.sentence a (List.ofFn ρ)).code = true → a.Holds (List.ofFn ρ) := by
  have ok : a.arity ≤ (List.ofFn ρ).length := by simpa using h
  simp only [matrixAt, premiseAt, Formula.Holds, Term.eval_binary, Term.eval_numeral,
    NumberTerms.eval_formula, packed_eval, variables_eval, Program.eval_conclusionAt,
    ZF.tupleConclusion_eq a _ ok]
  change (∀ p, Program.checkZF.eval (two p (ZF.Omega.sentence a (List.ofFn ρ)).code) = 1 →
    a.Holds (List.ofFn ρ)) ↔ _
  simp only [Program.eval_checkZF]

theorem tuple_specification (k : Nat) (a : Signed.Formula) (scope : a.arity ≤ k) :
    (instanceAt k a).Holds Fin.elim0 ↔ ZF.ReflAt k a := by
  rw [instanceAt, Formula.holds_close]
  simp only [matrix_iff k a scope]
  constructor
  · intro h xs len
    subst k
    simpa only [List.ofFn_getElem] using h (fun i : Fin xs.length ↦ xs[i.val])
  · intro h ρ
    exact h (List.ofFn ρ) List.length_ofFn

/-- Discharge the assumed denial and proof check before universally
closing the k number parameters. Both local premises remain explicit. -/
def deriveAt {k : Nat} {g : HistoryInduction.Language} {F : HistoryInduction.Family (k+1)}
    {a : Signed.Formula}
    (initial : HistoryInduction.Proof g
      [(NumberTerms.formula (variables k) a).neg, premiseAt k a]
      (HistoryInduction.nonempty g F))
    (advance : HistoryInduction.Proof g
      [(NumberTerms.formula (variables k) a).neg, premiseAt k a]
      (HistoryInduction.progressive g F)) :
    HistoryInduction.Proof g [] (instanceAt k a) :=
  HistoryInduction.Proof.close (A := matrixAt k a)
    (.allIntro (HistoryInduction.reflect g F initial advance))

end Reflection
end Arithmetic
end TimeTravelZF
