import TimeTravelZF.CertificateParameterPlug

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly Template
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template.Standard (Admissible Populated)
variable {n m j : Nat} {Γ : List (Formula m)} {A B : Formula m}
variable {slot : Slot 2} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}

/-- A deduction whose compiler works in every interpretation of its variables.
The threshold covers the fixed program heads appearing in imported conclusions. -/
structure Procedure (slot : Slot 2) (Γ : List (Formula m)) (A : Formula m) where
  run : ∀ {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m},
    slot.Good Δ → Admissible Δ σ w → (G : Ambient Δ w) → Output slot.language σ G Γ A

def Slot.stack (slot : Slot 2) (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w) :
    List (Formula m) → Ambient Δ w
  | [] => G
  | A :: Γ => (stack slot ok v G Γ).push ((slot.scope ok).syntaxOk (m := m)
      (e := (show slot.language.E m from σ)) (w := w)
      (show (slot.scope ok).Valid (m := m) σ w from v) A)

theorem Slot.stackEq (slot : Slot 2) (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (Γ : List (Formula m)) :
    (slot.stack ok v G Γ).tail 0 = slot.language.stack σ (G.tail 0) Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => exact congrArg (cons (slot.form σ A)) ih

namespace Procedure

def fixed {D : Formula j} (f : Fin j → Term m) (p : Proof [] D)
    (bound : Slot.formulaPeak D < slot.arity) : Procedure slot Γ (D.subst f) where
  run ok v G := by
    have h := slot.specialize ok v (slot.stack ok v G Γ) f p bound
    rw [slot.stackEq] at h
    exact h

def small (gt : 3 < slot.arity) (p : ArithmeticRow Γ A) : Procedure slot Γ A where
  run ok v G := slot.reuse ok v G p.raw (p.valid _ gt)

def logical (p : Derivation Γ A) : Procedure slot Γ A where
  run ok v G := slot.reuse ok v G (.logical p) trivial

def impIntro (p : Procedure slot (A :: Γ) B) : Procedure slot Γ (.imp A B) where
  run {_Δ w σ} ok v G :=
    Template.intro (S := slot.scope ok) (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) G (p.run ok v G)

def impElim (p : Procedure slot Γ (.imp A B)) (q : Procedure slot Γ A) : Procedure slot Γ B where
  run {_Δ w σ} ok v G :=
    Template.mp (S := slot.scope ok) (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) G (p.run ok v G) (q.run ok v G)

def conjLeft (p : Procedure slot Γ (.conj A B)) : Procedure slot Γ A where
  run {_Δ w σ} ok v G :=
    Template.fst (S := slot.scope ok) (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) G (p.run ok v G)

def conjRight (p : Procedure slot Γ (.conj A B)) : Procedure slot Γ B where
  run {_Δ w σ} ok v G :=
    Template.snd (S := slot.scope ok) (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) G (p.run ok v G)

def allIntro {D : Formula (m+1)} (p : Procedure slot (Γ.map Formula.weaken) D) :
    Procedure slot Γ (.all D) where
  run {_Δ w σ} ok v G :=
    (slot.binders ok).universal (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) G (p.run ok v.up G.up)

def allElim {D : Formula (m+1)} (t : Term m) (p : Procedure slot Γ (.all D)) :
    Procedure slot Γ (D.instantiate t) where
  run {_Δ w σ} ok v G :=
    (slot.binders ok).specialize (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) G t (p.run ok v G)

def induction (D : Formula (m+1)) (q : QuantifierFree D)
    (p : Procedure slot Γ (D.instantiate .zero))
    (r : Procedure slot (Γ.map Formula.weaken) (.imp D (atSuccessor D))) :
    Procedure slot Γ (.all D) where
  run {_Δ w σ} ok v G :=
    Template.induct (slot.binders ok) (slot.numerals ok) (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) G D q (p.run ok v G) (r.run ok v.up G.up)

end Procedure
end TimeTravelZF.Arithmetic.Certificate.Parameter
