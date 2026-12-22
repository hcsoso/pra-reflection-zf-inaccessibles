import TimeTravelZF.CertificateSessionMinimumMajorantLogic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Scan Assembly Template
open Pattern (eval consEval numeralEval)
variable {n m b r s i j : Nat} {ρ : Fin n → Nat} {C : Encoding n}
variable {e : C.E m} {Δ : List (Formula n)} {w g a u : Term n} {G : Ambient Δ w}
variable {Γ : List (Formula m)} {A : Formula m} {S : Scope C Δ}


namespace Budget

theorem replace (L : Binders S) (v : S.Valid e w) (sat : Pattern.Standard.sat ρ Δ)
    {x y : Term m} (X : Formula (m+1))
    (h : Budget ρ C e G b (annotated Γ (X.instantiate y) 14 (node (formula X) (node i j))))
    (p : Output C e G Γ (.eq x y)) (q : Output C e G Γ (X.instantiate x))
    (l : Covers b i (eval ρ p.code)) (r : Covers b j (eval ρ q.code)) :
    Covers b (annotated Γ (X.instantiate y) 14 (node (formula X) (node i j)))
      (eval ρ (replacementRow L v G X p q).code) := by
  change Covers _ _ (eval _ (replacement _ _ (C.form (C.push e) X) (C.expr e y) p.code q.code))
  have eq := Pattern.Standard.sound (L.inst v X y) ρ sat
  rw [Pattern.Standard.holds] at eq
  have z := h.enclose (.consAt (h.up.first.scope.form X (Nat.le_refl _)) (.consAt l r))
  simp only [replacement,Assembly.row,Scan.seq,consEval] at z ⊢
  rw [← eq]
  exact z

theorem nonzero (N : Numerals S) (v : S.Valid e w) (sat : Pattern.Standard.sat ρ Δ)
    (x : Term m)
    (h : Budget ρ C e G b (annotated Γ (.imp (.eq (.unary .succ x) .zero) .falsum) 15 0)) :
    Covers b (annotated Γ (.imp (.eq (.unary .succ x) .zero) .falsum) 15 0)
      (eval ρ (Template.nonzero (Γ := Γ) N v G x).code) := by
  change Covers _ _ (eval ρ (row w (C.stack e (G.tail 0) Γ) (apart (C.expr e x)) 15 .zero))
  have eq := Pattern.Standard.sound (pairMove 3 (pairMove 1 (N.succ v x) (N.zero v)) (.refl bottom)) ρ sat
  rw [Pattern.Standard.holds] at eq
  have z := h.enclose (u := .zero) (.fixed _)
  simp only [Assembly.row,Scan.seq,consEval] at z ⊢
  exact (congrArg (fun t => Covers b _ (node (node (eval ρ w)
    (node (eval ρ (C.stack e (G.tail 0) Γ)) t)) (node (eval ρ (.numeral 15)) (eval ρ .zero)))) eq).mp z

theorem injective (N : Numerals S) (v : S.Valid e w) (sat : Pattern.Standard.sat ρ Δ)
    (x y : Term m)
    (h : Budget ρ C e G b
      (annotated Γ (.imp (.eq (.unary .succ x) (.unary .succ y)) (.eq x y)) 16 0)) :
    Covers b (annotated Γ (.imp (.eq (.unary .succ x) (.unary .succ y)) (.eq x y)) 16 0)
      (eval ρ (Template.injective (Γ := Γ) N v G x y).code) := by
  change Covers _ _ (eval ρ (row w (C.stack e (G.tail 0) Γ)
    (injection (C.expr e x) (C.expr e y)) 16 .zero))
  have eq := Pattern.Standard.sound (pairMove 3 (pairMove 1 (N.succ v x) (N.succ v y))
    (.refl (equals (C.expr e x) (C.expr e y)))) ρ sat
  rw [Pattern.Standard.holds] at eq
  have z := h.enclose (u := .zero) (.fixed _)
  simp only [Assembly.row,Scan.seq,consEval] at z ⊢
  exact (congrArg (fun t => Covers b _ (node (node (eval ρ w)
    (node (eval ρ (C.stack e (G.tail 0) Γ)) t)) (node (eval ρ (.numeral 16)) (eval ρ .zero)))) eq).mp z

end Budget

theorem transfer (L : Binders S) (N : Numerals S) (sat : Pattern.Standard.sat ρ Δ)
    (v : S.Valid e w) (p : Proof Γ A) (eq : Needs C Δ e p) (h : Budget ρ C e G b (arithmetic p)) :
    Covers b (arithmetic p) (eval ρ (Template.transfer L N v G p eq).code) := by
  induction p generalizing w with
  | logical p => exact logical L sat v p h
  | equation p => cases p <;> exact h.enclose (.num _)
  | impIntro _ ih => exact h.enclose (ih v eq h.payload)
  | impElim _ _ ih jh | conjIntro _ _ ih jh =>
    exact h.enclose (.consAt (ih v eq.1 h.payload.first) (jh v eq.2 h.payload.second))
  | absurd _ ih | conjLeft _ ih | conjRight _ ih => exact h.enclose (ih v eq h.payload)
  | peirce | refl => exact h.enclose (u := .zero) (.fixed _)
  | allIntro _ ih => exact h.enclose (ih (S.extend v) eq h.up)
  | allElim t p ih =>
    exact h.specialize L v sat (Template.transfer L N v G p eq) (ih v eq h.payload.second)
  | exIntro t _ ih => exact h.enclose (.consAt (h.scope.expr t) (ih v eq h.payload.second))
  | exElim _ _ ih jh | induction _ _ _ _ ih jh =>
    exact h.enclose (.consAt (ih v eq.1 h.payload.first) (jh (S.extend v) eq.2 h.up.second))
  | replace X p q ih jh =>
    exact h.replace L v sat X (Template.transfer L N v G p eq.1)
      (Template.transfer L N v G q eq.2) (ih v eq.1 h.payload.second.first)
      (jh v eq.2 h.payload.second.second)
  | succNotZero x => exact h.nonzero N v sat x
  | succInj x y => exact h.injective N v sat x y

end TimeTravelZF.Arithmetic.Certificate.Majorant
