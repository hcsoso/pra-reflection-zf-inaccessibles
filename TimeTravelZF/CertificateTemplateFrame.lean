import TimeTravelZF.CertificateEndpointFree

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {Γ : List (Formula m)}
variable {A B : Formula m} {w g a b t p q : Term n}

/-- E m records the interpretation of the m free variables of the source proof.
The target width is a numerical term, independent of m. -/
structure Encoding (n : Nat) where
  E : Nat → Type
  push : ∀ {m}, E m → E (m+1)
  expr : ∀ {m}, E m → Term m → Term n

namespace Encoding
variable (C : Encoding n)

def form : {m : Nat} → C.E m → Formula m → Term n
  | _, _, .falsum => bottom
  | _, e, .eq x y => equals (C.expr e x) (C.expr e y)
  | _, e, .imp A B => arrow (form e A) (form e B)
  | _, e, .conj A B => Assembly.conj (form e A) (form e B)
  | _, e, .all A => bind (form (C.push e) A)
  | _, e, .ex A => cons (.numeral 5) (form (C.push e) A)

def stack (e : C.E m) (g : Term n) : List (Formula m) → Term n
  | [] => g
  | A :: Γ => cons (C.form e A) (stack e g Γ)

def free (e : C.E m) (A : Formula m) (h : QuantifierFree A) :
    Proof Δ (qfree (C.form e A)) := by
  match A with
  | .falsum => exact qBottom
  | .eq x y => exact qEquals _ _
  | .imp X Y =>
    have u : QuantifierFree X ∧ QuantifierFree Y := by cases h; exact ⟨by assumption,by assumption⟩
    exact qImp (free e X u.1) (free e Y u.2)
  | .conj X Y =>
    have u : QuantifierFree X ∧ QuantifierFree Y := by cases h; exact ⟨by assumption,by assumption⟩
    exact qConj (free e X u.1) (free e Y u.2)
  | .all _ => exact False.elim (by cases h)
  | .ex _ => exact False.elim (by cases h)

end Encoding

structure Scope (C : Encoding n) (Δ : List (Formula n)) where
  Valid : ∀ {m}, C.E m → Term n → Type
  extend : ∀ {m} {e : C.E m} {w}, Valid e w → Valid (C.push e) (.unary .succ w)
  term : ∀ {m} {e : C.E m} {w}, Valid e w → ∀ t : Term m, Proof Δ (expression w (C.expr e t))

variable {C : Encoding n} {e : C.E m}
namespace Scope
variable (S : Scope C Δ)

def syntaxOk {m : Nat} {e : C.E m} {w : Term n} (v : S.Valid e w) (A : Formula m) : Proof Δ (well w (C.form e A)) := by
  match A with
  | .falsum => exact bottomOk _
  | .eq x y => exact equalsOk (S.term v x) (S.term v y)
  | .imp X Y => exact arrowOk (syntaxOk v X) (syntaxOk v Y)
  | .conj X Y => exact andOk (syntaxOk v X) (syntaxOk v Y)
  | .all X => exact allOk (syntaxOk (S.extend v) X)
  | .ex X => exact exOk (syntaxOk (S.extend v) X)

def env (v : S.Valid e w) (h : Proof Δ (envOk w g)) (Γ : List (Formula m)) :
    Proof Δ (envOk w (C.stack e g Γ)) := by
  match Γ with
  | [] => exact h
  | A :: Γ => exact extendEnv (S.syntaxOk v A) (env v h Γ)

end Scope

structure Row (Δ : List (Formula n)) (w g a : Term n) where
  code : Term n
  check : Proof Δ (checked code w g a)

def Row.cast (h : Row Δ w g a) (eq : Proof Δ (.eq a b)) : Row Δ w g b :=
  ⟨h.code,h.check.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) eq))⟩

def Row.context (h : Row Δ w g a) (eq : Proof Δ (.eq g b)) : Row Δ w b a :=
  ⟨h.code,h.check.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode eq (.refl _)))⟩

def prefixOf : {Γ : List (Formula m)} → Position Γ A → List (Formula m)
  | _, .zero => []
  | _, .succ (B := B) i => B :: prefixOf i

def after : {Γ : List (Formula m)} → Position Γ A → List (Formula m)
  | _ :: Γ, .zero => Γ
  | _, .succ i => after i

theorem locate (C : Encoding n) (e : C.E m) (g : Term n) (i : Position Γ A) :
    C.stack e g Γ = prepend ((prefixOf i).map (C.form e))
      (cons (C.form e A) (C.stack e g (after i))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Encoding.stack,ih]
    rfl

def assumptionRow (ctx : Proof Δ (envOk w (C.stack e g Γ))) (ok : Proof Δ (well w (C.form e A)))
    (i : Position Γ A) : Row Δ w (C.stack e g Γ) (C.form e A) := by
  rw [locate C e g i] at ctx ⊢
  exact ⟨_,underPrefix _ ctx ok⟩

end TimeTravelZF.Arithmetic.Certificate.Template
