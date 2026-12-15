import TimeTravelZF.EvaluationProof
import TimeTravelZF.Weakening

/-!
# Deductions for closed quantifier-free instances

For a closed term, first evaluate the arguments, then apply the defining
equations of the fixed head program. A failed equality is refuted by stripping
common successors. Thus each ground instance has a PRA deduction of the
correct sign. No assertion of reflection for PRA is used.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.PRA
open PRLogic

def normalize : (t : Term 0) → Proof [] (.eq t (.numeral (t.eval Fin.elim0)))
  | .var i => Fin.elim0 i
  | .app f xs =>
    Proof.eqTrans (Proof.replaceArgs (.refl (.app f xs)) (fun i ↦ normalize (xs i)))
      (evaluationProof f (fun i ↦ (xs i).eval Fin.elim0))

def Proof.symmEq {n : Nat} {Γ : List (Formula n)} {x y : Term n}
    (e : Proof Γ (.eq x y)) : Proof Γ (.eq y x) := by
  let M : Formula (n+1) := .eq (.var 0) (x.rename Fin.succ)
  have inst (t : Term n) : M.instantiate t = .eq t x := by
    have idMap : (Fin.cases t Term.var : Fin (n+1) → Term n) ∘ Fin.succ = Term.var := by
      funext i
      rfl
    simp only [M, Formula.instantiate, Formula.subst, Term.subst, Fin.cases_zero,
      Term.subst_rename, idMap, Term.subst_var]
  rw [← inst]
  apply Proof.replace M e
  rw [inst]
  exact .refl _

private def hyp {A : Formula 0} : Proof [A] A := .logical (.premise .zero)

def unequalNumerals : (i j : Nat) → i ≠ j →
    Proof (n := 0) [] (.neg (.eq (.numeral i) (.numeral j)))
  | 0, 0, h => False.elim (h rfl)
  | 0, j+1, _ =>
    .impIntro (.impElim (.succNotZero (.numeral j)) (Proof.symmEq hyp))
  | i+1, 0, _ => .succNotZero (.numeral i)
  | i+1, j+1, h =>
    .impIntro (.impElim (under _ (unequalNumerals i j (fun e ↦ h (congrArg Nat.succ e))))
      (.impElim (.succInj (.numeral i) (.numeral j)) hyp))

/-- A deduction paired with the corresponding mathematical test on closed terms. -/
inductive Answer (A : Formula 0) : Type where
  | yes : A.Holds Fin.elim0 → Proof [] A → Answer A
  | no : (¬ A.Holds Fin.elim0) → Proof [] A.neg → Answer A

def answerEq (x y : Term 0) : Answer (.eq x y) := by
  by_cases h : x.eval Fin.elim0 = y.eval Fin.elim0
  · have p := normalize x
    rw [h] at p
    exact .yes h (Proof.eqTrans p (Proof.symmEq (normalize y)))
  · let E := Formula.eq x y
    have wrong : Proof [E] (.eq (.numeral (x.eval Fin.elim0)) (.numeral (y.eval Fin.elim0))) :=
      Proof.eqTrans (under E (Proof.symmEq (normalize x)))
        (Proof.eqTrans hyp (under E (normalize y)))
    exact .no h (.impIntro (.impElim (under E (unequalNumerals _ _ h)) wrong))

private def answerConj {A B : Formula 0} : Answer A → Answer B → Answer (.conj A B)
  | .yes ha a, .yes hb b => .yes ⟨ha, hb⟩ (.conjIntro a b)
  | .no ha a, _ => .no (fun h ↦ ha h.1) (.impIntro (.impElim (under _ a) (.conjLeft hyp)))
  | _, .no hb b => .no (fun h ↦ hb h.2) (.impIntro (.impElim (under _ b) (.conjRight hyp)))

private def answerImp {A B : Formula 0} : Answer A → Answer B → Answer (.imp A B)
  | .no ha a, _ => .yes (fun h ↦ False.elim (ha h))
      (.impIntro (.absurd (.impElim (under _ a) hyp)))
  | _, .yes hb b => .yes (fun _ ↦ hb) (.impIntro (under _ b))
  | .yes ha a, .no hb b => .no (fun f ↦ hb (f ha))
      (.impIntro (.impElim (under _ b) (.impElim hyp (under _ a))))

def answer : (A : Formula 0) → QuantifierFree A → Answer A
  | .falsum, _ => .no (fun h ↦ h) (.impIntro hyp)
  | .eq x y, _ => answerEq x y
  | .conj A B, q =>
    answerConj (answer A (by cases q; assumption)) (answer B (by cases q; assumption))
  | .imp A B, q =>
    answerImp (answer A (by cases q; assumption)) (answer B (by cases q; assumption))
  | .all _, q => False.elim (by cases q)
  | .ex _, q => False.elim (by cases q)

def groundProof {A : Formula 0} (q : QuantifierFree A) (h : A.Holds Fin.elim0) : Proof [] A :=
  match answer A q with
  | .yes _ d => d
  | .no hn _ => False.elim (hn h)

def groundRefutation {A : Formula 0} (q : QuantifierFree A) (h : ¬ A.Holds Fin.elim0) :
    Proof [] A.neg :=
  match answer A q with
  | .yes ht _ => False.elim (h ht)
  | .no _ d => d

end TimeTravelZF.Arithmetic.PRA
