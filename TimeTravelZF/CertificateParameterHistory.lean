import TimeTravelZF.CertificateParameterAxiom

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Stable Admissible Populated)
open HistoryInduction (Language Family member more instanceFor)
variable {m : Nat} {Δ : List (Formula 2)} {w g a : Term 2} {σ : Slots 2 m}
variable {L : Language}
variable (slot : Slot 2)

variable {G : Ambient Δ w}

def safeTI (d : Nat) :
    {m : Nat} → {Γ : List (Formula m)} → {A : Formula m} → HistoryInduction.Proof L Γ A → Prop
  | _, _, _, .arithmetic p => safe d p
  | _, _, _, .ti _ => True
  | _, _, _, .impIntro p => safeTI d p
  | _, _, _, .mp p q => safeTI d p ∧ safeTI d q
  | _, _, _, .allIntro p => safeTI d p

def universal (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G) (Γ : List (Formula m))
    {B : Formula (m+1)}
    (r : HistoryRow L Δ (.unary .succ w)
      (slot.language.stack (extend σ) (G.up.tail 0) (Γ.map Formula.weaken)) (slot.form (extend σ) B)) :
    HistoryRow L Δ w (slot.language.stack σ (G.tail 0) Γ) (slot.form σ (.all B)) := by
  have ctx := (slot.scope ok).env (m := m) (w := w)
    (e := (show slot.language.E m from σ)) (show (slot.scope ok).Valid (m := m) σ w from v) (G.valid 0) Γ
  let child := r.context ((slot.binders ok).shift (m := m) (w := w)
    (e := (show slot.language.E m from σ)) (show (slot.scope ok).Valid (m := m) σ w from v) G Γ)
  cases Γ with
  | nil =>
    have e := u.eqn 0
    have h := (mapTwo Context.valid e.symmEq (.refl _)).eqTrans ctx
    exact (HistoryRow.general h (child.context (mapOne Shift.liftContext e))).context e.symmEq
  | cons A Γ => exact HistoryRow.general ctx child

def transferTI (ok : slot.Good Δ) (compat : slot.Compatible L) {m : Nat} {σ : Slots 2 m} {w : Term 2} {G : Ambient Δ w}
    (v : Admissible Δ σ w) (u : Populated G) {Γ : List (Formula m)} {A : Formula m}
    (h : HistoryInduction.Proof L Γ A) : safeTI slot.arity h →
    HistoryRow L Δ w (slot.language.stack σ (G.tail 0) Γ) (slot.form σ A) := by
  match h with
  | .arithmetic p => exact fun t => (slot.reuse ok v G p t).history L
  | .ti D =>
    have ctx := (slot.scope ok).env (m := m) (w := w) (e := (show slot.language.E m from σ))
      (show (slot.scope ok).Valid (m := m) σ w from v) (G.valid 0) Γ
    exact fun _ => slot.inductionRow ok v ctx L compat D
  | .impIntro p => exact fun t => (transferTI ok compat v u p t).discharge
  | .mp p q => exact fun t => HistoryRow.apply (transferTI ok compat v u p t.1) (transferTI ok compat v u q t.2)
  | .allIntro p => exact fun t => slot.universal ok v u Γ (transferTI ok compat v.up u.up p t)

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
