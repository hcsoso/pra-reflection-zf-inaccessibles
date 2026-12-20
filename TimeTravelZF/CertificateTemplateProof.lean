import TimeTravelZF.CertificateTemplateNumber

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n m : Nat} {Δ : List (Formula n)} {Γ : List (Formula m)}
variable {A B : Formula m} {w g a b t p q : Term n}
variable {C : Encoding n} {S : Scope C Δ} {e : C.E m}

/-- Only equations actually used by this derivation must survive the interpretation. -/
def Needs (C : Encoding n) (Δ : List (Formula n)) :
    {m : Nat} → C.E m → {Γ : List (Formula m)} → {A : Formula m} → Proof Γ A → Type
  | _, _, _, _, .logical _ => Unit
  | _, e, _, A, .equation h => LocalEquation C Δ e (equation h) A
  | _, e, _, _, .impIntro h => Needs C Δ e h
  | _, e, _, _, .impElim h r => Needs C Δ e h × Needs C Δ e r
  | _, e, _, _, .absurd h => Needs C Δ e h
  | _, _, _, _, .peirce => Unit
  | _, e, _, _, .conjIntro h r => Needs C Δ e h × Needs C Δ e r
  | _, e, _, _, .conjLeft h => Needs C Δ e h
  | _, e, _, _, .conjRight h => Needs C Δ e h
  | _, e, _, _, .allIntro h => Needs C Δ (C.push e) h
  | _, e, _, _, .allElim _ h => Needs C Δ e h
  | _, e, _, _, .exIntro _ h => Needs C Δ e h
  | _, e, _, _, .exElim h r => Needs C Δ e h × Needs C Δ (C.push e) r
  | _, _, _, _, .refl _ => Unit
  | _, e, _, _, .replace _ h r => Needs C Δ e h × Needs C Δ e r
  | _, _, _, _, .succNotZero _ => Unit
  | _, _, _, _, .succInj _ _ => Unit
  | _, e, _, _, .induction _ _ h r => Needs C Δ e h × Needs C Δ (C.push e) r

def transfer (L : Binders S) (N : Numerals S) {m : Nat} {e : C.E m} {w : Term n}
    (v : S.Valid e w) (G : Ambient Δ w) {Γ : List (Formula m)} {A : Formula m}
    (h : Proof Γ A) (eq : Needs C Δ e h) : Output C e G Γ A := by
  match h with
  | .logical h => exact logical L v G h
  | .equation h => exact equationAt v G h eq
  | .impIntro h => exact intro v G (transfer L N v G h eq)
  | .impElim h r => exact mp v G (transfer L N v G h eq.1) (transfer L N v G r eq.2)
  | .absurd h =>
    exact ⟨_,explode (S.env v (G.valid 0) _) (S.syntaxOk v _) (transfer L N v G h eq).check⟩
  | .peirce => exact classicalRow (S.env v (G.valid 0) _) (S.syntaxOk v _) (S.syntaxOk v _)
  | .conjIntro h r =>
    exact ⟨_,pairRow (S.env v (G.valid 0) _) (S.syntaxOk v _) (S.syntaxOk v _)
      (transfer L N v G h eq.1).check (transfer L N v G r eq.2).check⟩
  | .conjLeft h => exact fst v G (transfer L N v G h eq)
  | .conjRight h => exact snd v G (transfer L N v G h eq)
  | .allIntro h => exact L.universal v G (transfer L N (S.extend v) G.up h eq)
  | .allElim t h => exact L.specialize v G t (transfer L N v G h eq)
  | .exIntro t h => exact L.witness v G t (transfer L N v G h eq)
  | .exElim h r =>
    exact L.eliminate v G (transfer L N v G h eq.1) (transfer L N (S.extend v) G.up r eq.2)
  | .refl t => exact ⟨_,reflRow (S.env v (G.valid 0) _) (S.term v t)⟩
  | .replace X h r =>
    exact replacementRow L v G X (transfer L N v G h eq.1) (transfer L N v G r eq.2)
  | .succNotZero x => exact nonzero N v G x
  | .succInj x y => exact injective N v G x y
  | .induction X qf h r =>
    exact induct L N v G X qf (transfer L N v G h eq.1) (transfer L N (S.extend v) G.up r eq.2)

end TimeTravelZF.Arithmetic.Certificate.Template
