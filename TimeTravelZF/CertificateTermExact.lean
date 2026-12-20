import TimeTravelZF.CertificateTerm

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Expression
open Coding Scan.MP PRLogic

def Recognizes (x : Nat) :=
  (∀ n, V x n = 1 → ∃ t : Term n, x = term t) ∧
  (∀ n m, C x n = m+1 → ∃ v : Fin m → Term n, x = terms v)

theorem invertApp (p n : Nat) (ih : ∀ y, y < node 1 p → Recognizes y)
    (good : V (node 1 p) n = 1) : ∃ t : Term n, node 1 p = term t := by
  have nz : sndN p ≠ 0 := by
    intro e
    rw [appEmpty _ _ e] at good
    contradiction
  have hp : p ≠ 0 := by intro e; exact nz (by rw [e,sndZero])
  obtain ⟨q,s,rfl⟩ : ∃ q s, p = node q s := ⟨_,_,fields p hp⟩
  rw [sndNode] at nz
  obtain ⟨a,b,rfl⟩ : ∃ a b, s = node a b := ⟨_,_,fields s nz⟩
  rw [appValue] at good
  split at good
  rotate_left
  · exact False.elim (Nat.zero_ne_one good)
  next va =>
    split at good
    rotate_left
    · exact False.elim (Nat.zero_ne_one good)
    next vb =>
      have lt : node a b < node 1 (node q (node a b)) :=
        Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)
      obtain ⟨f,hf⟩ := (Symbol.invert a).1 q va
      obtain ⟨xs,hx⟩ := (ih b (Nat.lt_trans (right_lt_node _ _) lt)).2 n q vb
      exact ⟨.app f xs,by rw [hf,hx,term]; rfl⟩

theorem invertNode (i p n : Nat) (ih : ∀ y, y < node i p → Recognizes y)
    (good : V (node i p) n = 1) : ∃ t : Term n, node i p = term t := by
  by_cases app : i = 1
  · subst i; exact invertApp p n ih good
  rw [nodeV] at good
  simp only [app,↓reduceIte] at good
  split at good <;> try contradiction
  next e =>
    subst i
    split at good <;> try contradiction
    next h => exact ⟨.var ⟨p,h⟩,rfl⟩

theorem invert (x : Nat) : Recognizes x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 0
    · subst x
      constructor
      · intro n h; rw [emptyV] at h; contradiction
      · intro n m h
        rw [emptyC] at h
        have zero : m = 0 := by omega
        subst m
        exact ⟨Fin.elim0,rfl⟩
    obtain ⟨i,p,rfl⟩ : ∃ i p, x = node i p := ⟨_,_,fields x e⟩
    refine ⟨fun n => invertNode i p n ih,?_⟩
    intro n m h
    rw [consC] at h
    split at h <;> try omega
    next vi =>
      split at h <;> try omega
      next z =>
        obtain ⟨f,hf⟩ := (ih i (left_lt_node _ _)).1 n vi
        cases m with
        | zero => omega
        | succ m =>
          obtain ⟨xs,hx⟩ := (ih p (right_lt_node _ _)).2 n m (by omega)
          exact ⟨Fin.cases f xs,by rw [hf,hx]; rfl⟩


theorem validIff (x n : Nat) :
    valid.eval (Stopping.two x n) = 1 ↔ ∃ t : Term n, x = term t := by
  constructor
  · exact (invert x).1 n
  · rintro ⟨t,rfl⟩; exact forward t

theorem countIff (x n m : Nat) :
    count.eval (Stopping.two x n) = m+1 ↔ ∃ v : Fin m → Term n, x = terms v := by
  constructor
  · exact (invert x).2 n m
  · rintro ⟨v,rfl⟩; exact vectorOK v fun i => forward _

end TimeTravelZF.Arithmetic.Certificate.Expression