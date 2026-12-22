import TimeTravelZF.CertificateSessionMinimumMajorantScope
import TimeTravelZF.CertificateSessionMinimumStandard

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Scan Assembly Template
open Pattern (eval consEval numeralEval)
variable {n m b r s i j : Nat} {ρ : Fin n → Nat} {C : Encoding n}
variable {e : C.E m} {Δ : List (Formula n)} {w g a u : Term n} {G : Ambient Δ w}
variable {Γ : List (Formula m)} {A : Formula m} {S : Scope C Δ}

theorem castCode {g' : Term n} (eq : Row Δ w g a = Row Δ w g' a)
    (eg : g = g') (r : Row Δ w g' a) : (Eq.mpr eq r).code = r.code := by
  cases eg
  rfl

theorem assumptionCode (ctx : Proof Δ (envOk w (C.stack e g Γ))) (ok : Proof Δ (well w (C.form e A)))
    (p : Position Γ A) : (assumptionRow ctx ok p).code =
      row w (C.stack e g Γ) (C.form e A) 0 (.numeral (position p)) := by
  have l : (prefixOf p).length = position p := by
    clear ctx ok
    induction p with
    | zero => rfl
    | succ _ ih => rw [prefixOf,List.length_cons,position,ih]
  unfold assumptionRow
  rw [castCode _ (locate C e g p)]
  simp only [atDepth,indexCode,List.length_map,l,← locate]

namespace Budget

theorem enclose (h : Budget ρ C e G b (annotated Γ A i j))
    (d : Covers b j (eval ρ u)) :
    Covers b (annotated Γ A i j)
      (eval ρ (row w (C.stack e (G.tail 0) Γ) (C.form e A) i u)) :=
  .consAt (h.seq (Nat.le_of_lt left)) (.consAt (.num _) d)

theorem payload (h : Budget ρ C e G b (annotated Γ A i j)) : Budget ρ C e G b j :=
  h.narrow (Nat.le_of_lt (Nat.lt_trans right right))

theorem first (h : Budget ρ C e G b (node i j)) : Budget ρ C e G b i :=
  h.narrow (Nat.le_of_lt left)

theorem second (h : Budget ρ C e G b (node i j)) : Budget ρ C e G b j :=
  h.narrow (Nat.le_of_lt right)

theorem up (h : Budget ρ C e G b (annotated Γ A i j)) :
    Budget ρ C (C.push e) G.up b j :=
  h.push (Nat.lt_trans right right)

theorem specialize (L : Binders S) (v : S.Valid e w) (sat : Pattern.Standard.sat ρ Δ)
    {X : Formula (m+1)} {t : Term m}
    (h : Budget ρ C e G b (annotated Γ (X.instantiate t) 6 (node (term t) j)))
    (q : Output C e G Γ (.all X)) (ch : Covers b j (eval ρ q.code)) :
    Covers b (annotated Γ (X.instantiate t) 6 (node (term t) j))
      (eval ρ (L.specialize v G t q).code) := by
  change Covers _ _ (eval _ (row _ _ (instanceOf (C.form (C.push e) X) (C.expr e t)) 6
    (cons (C.expr e t) q.code)))
  have eq := Pattern.Standard.sound (L.inst v X t) ρ sat
  rw [Pattern.Standard.holds] at eq
  have u := h.enclose (.consAt (h.scope.expr t) ch)
  simp only [Assembly.row,Scan.seq,consEval] at u ⊢
  rw [← eq]
  exact u

end Budget

theorem logical (L : Binders S) (sat : Pattern.Standard.sat ρ Δ)
    (v : S.Valid e w) (p : Derivation Γ A) (h : Budget ρ C e G b (logic p)) :
    Covers b (logic p) (eval ρ (Template.logical L v G p).code) := by
  induction p generalizing w with
  | premise p =>
    rw [Template.logical,assumptionCode]
    exact h.enclose (.num _)
  | impIntro _ ih => exact h.enclose (ih v h.payload)
  | impElim _ _ ih jh => exact h.enclose (.consAt (ih v h.payload.first) (jh v h.payload.second))
  | conjLeft _ ih | conjRight _ ih => exact h.enclose (ih v h.payload)
  | allIntro _ ih => exact h.enclose (ih (S.extend v) h.up)
  | allElim t p ih => exact h.specialize L v sat (Template.logical L v G p) (ih v h.payload.second)
  | exElim _ _ ih jh =>
    exact h.enclose (.consAt (ih v h.payload.first) (jh (S.extend v) h.up.second))

end TimeTravelZF.Arithmetic.Certificate.Majorant
