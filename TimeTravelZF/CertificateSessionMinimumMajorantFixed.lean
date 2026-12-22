import TimeTravelZF.CertificateSessionMinimumMajorantProof
import TimeTravelZF.CertificateParameterProcedure

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Majorant
open Coding Program Stopping PRLogic PRA Scan Assembly Template Parameter
open Pattern (eval consEval numeralEval Slots)
open Template.Standard (Admissible)
variable {m k b r : Nat} {ρ : Fin 2 → Nat}
variable {Δ : List (Formula 2)} {w g a u : Term 2} {G : Ambient Δ w}
variable {Γ : List (Formula m)} {A : Formula m} {S : Slot 2} {σ : Slots 2 m}

theorem castOut {a' : Term 2} (eq : Row Δ w g a = Row Δ w g a')
    (ea : a = a') (r : Row Δ w g a') : (Eq.mpr eq r).code = r.code := by
  cases ea
  rfl

set_option pp.maxSteps 120
set_option maxHeartbeats 90000
theorem fixed (sat : Pattern.Standard.sat ρ Δ) (v : Admissible Δ σ w)
    (p : Proof [] A) (h : Budget ρ (Standard.language 2) (m := m) σ G b (arithmetic p)) :
    Covers b (arithmetic p) (eval ρ (Standard.applyFixed v G p).code) := by
  unfold Standard.applyFixed
  refine Eq.mpr (congrArg (fun z => Covers b (arithmetic p) (eval ρ z))
    (castOut (congrArg (Row Δ w (G.tail 0)) (Standard.pattern σ A).symm)
      (Standard.pattern σ A).symm (Standard.reuse v G p))) ?_
  exact transfer (Standard.binders Δ) (Standard.numerals Δ) sat (m := m) (e := σ) (G := G) (show (Standard.scope Δ).Valid (m := m) σ w from v) p
    (Standard.discharge Δ σ p) h

theorem move {z : Term 2} {x : Nat} (r : Row Δ w g a) (p : Proof Δ (.eq a z))
    (h : Covers b x (eval ρ r.code)) : Covers b x (eval ρ (r.cast p).code) := h

theorem specialize (sat : Pattern.Standard.sat ρ Δ) (ok : S.Good Δ) (v : Admissible Δ σ w)
    (f : Fin k → Term m) {D : Formula k} (p : Proof [] D) (lt : Slot.formulaPeak D < S.arity)
    (h : Budget ρ (Standard.language 2) (m := k) (S.plug σ f) G b (arithmetic p)) :
    Covers b (arithmetic p) (eval ρ (S.specialize ok v G f p lt).code) := by
  unfold Slot.specialize
  have e := (S.plugForm σ f D).symm
  let r := (Standard.applyFixed (S.plugOk ok v f) G p).cast (S.staticForm (Δ := Δ) (S.plug σ f) D lt)
  refine Eq.mpr (congrArg (fun z => Covers b (arithmetic p) (eval ρ z))
    (castOut (congrArg (Row Δ w (G.tail 0)) e) e r)) ?_
  refine move (Standard.applyFixed (S.plugOk ok v f) G p) (S.staticForm (Δ := Δ) (S.plug σ f) D lt) ?_
  exact fixed (G := G) (b := b) (ρ := ρ) sat (S.plugOk ok v f) p h

theorem castCtx {g' : Term 2} (eq : Row Δ w g a = Row Δ w g' a)
    (eg : g = g') (r : Row Δ w g a) : (Eq.mp eq r).code = r.code := by
  cases eg
  rfl

theorem procedure (sat : Pattern.Standard.sat ρ Δ) (ok : S.Good Δ) (v : Admissible Δ σ w)
    (f : Fin k → Term m) {D : Formula k} (p : Proof [] D) (lt : Slot.formulaPeak D < S.arity)
    (h : Budget ρ (Standard.language 2) (m := k) (S.plug σ f) (S.stack ok v G Γ) b (arithmetic p)) :
    Covers b (arithmetic p)
      (eval ρ ((Procedure.fixed (slot := S) (Γ := Γ) f p lt).run ok v G).code) := by
  simp only [Procedure.fixed]
  have e := S.stackEq ok v G Γ
  refine Eq.mpr (congrArg (fun z => Covers b (arithmetic p) (eval ρ z))
    (castCtx (congrArg (fun g => Row Δ w g (S.form σ (D.subst f))) e) e
      (S.specialize ok v (S.stack ok v G Γ) f p lt))) ?_
  exact specialize (G := S.stack ok v G Γ) sat ok v f p lt h

theorem reuse (sat : Pattern.Standard.sat ρ Δ) (ok : S.Good Δ) (v : Admissible Δ σ w)
    (p : Proof Γ A) (safe : Slot.safe S.arity p)
    (h : Budget ρ S.language (m := m) σ G b (arithmetic p)) :
    Covers b (arithmetic p) (eval ρ (S.reuse ok v G p safe).code) :=
  transfer (S.binders ok) (S.numerals ok) sat (m := m) (e := σ) (G := G) (show (S.scope ok).Valid (m := m) σ w from v) p (S.discharge Δ σ p safe) h

theorem small (sat : Pattern.Standard.sat ρ Δ) (ok : S.Good Δ) (v : Admissible Δ σ w)
    (gt : 3 < S.arity) (p : ArithmeticRow Γ A)
    (h : Budget ρ S.language (m := m) σ G b (arithmetic p.raw)) :
    Covers b (arithmetic p.raw) (eval ρ ((Procedure.small (slot := S) gt p).run ok v G).code) :=
  reuse sat ok v p.raw (p.valid _ gt) h

end TimeTravelZF.Arithmetic.Certificate.Majorant
