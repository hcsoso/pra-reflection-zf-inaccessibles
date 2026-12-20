import TimeTravelZF.CertificateVaryingRaw

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying.RawCode
open Aux ZF ZF.ObjectTranslation Aux.Raw
variable {n m r s u v i j k l : Nat} {Γ : ZF.Context} {D A : ZF.Formula}

open F
variable {G H : Ctx}

theorem transportEq (A : ZF.Formula) (π : Nat → Nat)
    (sc : A.Scoped (u+2)) (sc' : A.Scoped (v+2))
    (h : ∀ x, x < u → π x < n) (h' : ∀ x, x < v → π x < r)
    (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (hi' : i < r) (hj' : j < r) (hk' : k < r) (hl' : l < r)
    (a : F.eq i k ∈ G) (b : F.eq j l ∈ G)
    (a' : F.eq i k ∈ H) (b' : F.eq j l ∈ H)
    (pos : embed (A.rename (push i (push j π))) ∈ G)
    (neg : (embed (A.rename (push k (push l π)))).neg ∈ G)
    (pos' : embed (A.rename (push i (push j π))) ∈ H)
    (neg' : (embed (A.rename (push k (push l π)))).neg ∈ H) :
    (Raw.transportTest (m := m) A π sc h hi hj hk hl a b pos neg).erase =
    (Raw.transportTest (m := s) A π sc' h' hi' hj' hk' hl' a' b' pos' neg').erase := by
  simp only [Raw.transportTest,Der.erase]
  congr 1
  apply compare

theorem family {I : Type} {w : Nat} (env : I → Fin w → Nat)
    (n m : I → Nat) (i j k l : Nat) (G : I → Ctx) (q : I → Nat)
    (A : ZF.Formula) (π : Nat → Nat)
    (sc : ∀ z, A.Scoped (q z+2)) (h : ∀ z x, x < q z → π x < n z)
    (hi : ∀ z, i < n z) (hj : ∀ z, j < n z) (hk : ∀ z, k < n z) (hl : ∀ z, l < n z)
    (a : ∀ z, F.eq i k ∈ G z) (b : ∀ z, F.eq j l ∈ G z)
    (pos : ∀ z, embed (A.rename (push i (push j π))) ∈ G z)
    (neg : ∀ z, (embed (A.rename (push k (push l π)))).neg ∈ G z) :
    UniformTree env (fun z => (Raw.transportTest (m := m z) A π (sc z) (h z)
      (hi z) (hj z) (hk z) (hl z) (a z) (b z) (pos z) (neg z)).erase) := by
  by_cases yes : Nonempty I
  · obtain ⟨z⟩ := yes
    let t := (Raw.transportTest (m := m z) A π (sc z) (h z)
      (hi z) (hj z) (hk z) (hl z) (a z) (b z) (pos z) (neg z)).erase
    refine sameAddress env t _ ?_
    intro y Γ
    exact congrArg (fun u => Replay.Numeric.Source.Quote.addr u Γ)
      (transportEq A π (sc y) (sc z) (h y) (h z) (hi y) (hj y) (hk y) (hl y)
        (hi z) (hj z) (hk z) (hl z) (a y) (b y) (a z) (b z) (pos y) (neg y) (pos z) (neg z))
  · intro G _
    exact ⟨.zero,fun j => False.elim (yes ⟨j⟩)⟩

end TimeTravelZF.Arithmetic.Certificate.Varying.RawCode