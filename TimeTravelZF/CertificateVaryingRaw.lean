import TimeTravelZF.CertificateVaryingAtomic

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying.RawCode
open Aux ZF ZF.ObjectTranslation Aux.Raw
variable {n m r s u v i j k l : Nat} {Γ : ZF.Context} {D A : ZF.Formula}

open F
theorem reassociate (Γ : ZF.Context) :
    (Γ.map ZF.Formula.lift).map embed = (Γ.map embed).map F.lift := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => simp only [List.map_cons, ZF.Formula.lift, F.lift, embed_rename, ih]

theorem reopen (B : ZF.Formula) : ((B.rename (ZF.up Nat.succ)).instantiate 0) = B := by
  have cancel : ZF.push 0 id ∘ ZF.up Nat.succ = id := by funext i; cases i <;> rfl
  rw [ZF.Formula.instantiate, ZF.Formula.rename_comp, cancel, ZF.Formula.rename_id]

theorem dropRename (A : ZF.Formula) :
    (A.rename (ZF.up Nat.succ)).rename (ZF.push 0 id) = A := reopen A

theorem eraseMp {G H : Ctx} (e : Der n m G = Der n m H) (p : Der n m G) (h : G = H) :
    (e.mp p).erase = p.erase := by subst H; rfl

theorem compare {σ τ : Nat → Nat} (sc : A.Scoped u) (sc' : A.Scoped v)
    (hs : ∀ i, i < u → σ i < n) (ht : ∀ i, i < u → τ i < n)
    (hs' : ∀ i, i < v → σ i < r) (ht' : ∀ i, i < v → τ i < r)
    (eq : ∀ i, i < u → identity.Related Γ (σ i) (τ i))
    (eq' : ∀ i, i < v → identity.Related Γ (σ i) (τ i))
    (pos : (identity.translate A).rename σ ∈ Γ)
    (neg : ((identity.translate A).rename τ).neg ∈ Γ) :
    Der.erase (congruence (Raw.rules m) A sc hs ht eq pos neg) =
    Der.erase (congruence (Raw.rules s) A sc' hs' ht' eq' pos neg) := by
  induction A generalizing u v n r Γ σ τ with
  | eq i j | mem i j =>
    rw [congruence.eq_1 (Raw.rules m),congruence.eq_1 (Raw.rules s)]
    apply atomic
  | neg a ih =>
    rw [congruence.eq_1 (Raw.rules m),congruence.eq_1 (Raw.rules s)]
    simp only [Raw.rules,Der.erase]
    congr 1
    apply ih
  | conj a b ha hb =>
    rw [congruence.eq_1 (Raw.rules m),congruence.eq_1 (Raw.rules s)]
    simp only [Raw.rules,Der.erase]
    congr 2
    · apply ha
    · apply hb
  | ex a ih =>
    rw [congruence.eq_1 (Raw.rules m),congruence.eq_1 (Raw.rules s)]
    simp only [Raw.rules,Der.erase]
    congr 1
    simp (disch := simp only [List.map_cons,reassociate,F.inst,embed_rename,
      ZF.Formula.instantiate,embed,reopen]) only [eraseMp,BinderCode.eraseMpr,Der.erase]
    congr 1
    erw [BinderCode.eraseMpr,BinderCode.eraseMpr,BinderCode.eraseMpr,BinderCode.eraseMpr]
    · apply ih
    all_goals simp only [List.map_cons,reassociate,embed_rename,embed,dropRename]

end TimeTravelZF.Arithmetic.Certificate.Varying.RawCode