import TimeTravelZF.CertificateTemplateLogic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {Γ : List (Formula m)}
variable {A B : Formula m} {w g a b t p q : Term n}
variable {C : Encoding n} {S : Scope C Δ} {e : C.E m}

structure Numerals (S : Scope C Δ) where
  zero : ∀ {m} {e : C.E m} {w}, S.Valid e w → Proof Δ (.eq (C.expr e .zero) zeroCode)
  succ : ∀ {m} {e : C.E m} {w}, S.Valid e w → ∀ t : Term m,
    Proof Δ (.eq (C.expr e (.unary .succ t)) (successorCode (C.expr e t)))
  advance : ∀ {m} {e : C.E m} {w}, S.Valid e w → ∀ A : Formula (m+1),
    Proof Δ (.eq (C.form (C.push e) (atSuccessor A)) (nextFormula (C.form (C.push e) A)))

def pairMove {x y : Term n} (j : Nat) (l : Proof Δ (.eq x a)) (r : Proof Δ (.eq y b)) :
    Proof Δ (.eq (cons (.numeral j) (cons x y)) (cons (.numeral j) (cons a b))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode l r)

def nonzero (N : Numerals S) (v : S.Valid e w) (G : Ambient Δ w)
    (x : Term m) : Output C e G Γ (.imp (.eq (.unary .succ x) .zero) .falsum) := by
  have h := apartRow (S.env v (G.valid 0) Γ) (S.term v x)
  exact Row.cast ⟨_,h⟩ (pairMove 3 (pairMove 1 (N.succ v x) (N.zero v)) (.refl bottom)).symmEq

def injective (N : Numerals S) (v : S.Valid e w) (G : Ambient Δ w)
    (x y : Term m) : Output C e G Γ (.imp (.eq (.unary .succ x) (.unary .succ y)) (.eq x y)) := by
  have h := injectionRow (S.env v (G.valid 0) Γ) (S.term v x) (S.term v y)
  have r := pairMove 1 (N.succ v x) (N.succ v y)
  exact Row.cast ⟨_,h⟩ (pairMove 3 r (.refl (equals (C.expr e x) (C.expr e y)))).symmEq

def induct (L : Binders S) (N : Numerals S) (v : S.Valid e w) (G : Ambient Δ w)
    (X : Formula (m+1)) (qf : QuantifierFree X)
    (l : Output C e G Γ (X.instantiate .zero))
    (r : Output C (C.push e) G.up (Γ.map Formula.weaken) (.imp X (atSuccessor X))) :
    Output C e G Γ (.all X) := by
  have base := (L.inst v X .zero).eqTrans
    (mapTwo Substitution.instantiate (.refl _) (N.zero v))
  have step := pairMove 3 (.refl (C.form (C.push e) X)) (N.advance v X)
  have recu := Row.context (Row.cast r step) (L.shift v G Γ)
  exact ⟨_,inductionRow (S.env v (G.valid 0) Γ) (S.syntaxOk (S.extend v) X)
    (C.free _ X qf) (Row.cast l base).check recu.check⟩

def LocalEquation (C : Encoding n) (Δ : List (Formula n)) (e : C.E m)
    (d : Nat) : Formula m → Type
  | .eq x y => Proof Δ (.eq (.binary Base.Equations.result (C.expr e x) (.numeral d)) (C.expr e y))
  | _ => Empty

def equationAt (v : S.Valid e w) (G : Ambient Δ w) (h : Equation A)
    (eq : LocalEquation C Δ e (equation h) A) : Output C e G Γ A := by
  cases A with
  | eq x y =>
    exact ⟨_,equationRow (S.env v (G.valid 0) Γ) (S.term v x) (S.term v y)
      (d := .numeral (equation h)) eq⟩
  | _ => cases h

end TimeTravelZF.Arithmetic.Certificate.Template
