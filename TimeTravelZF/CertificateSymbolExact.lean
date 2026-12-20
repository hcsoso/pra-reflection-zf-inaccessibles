import TimeTravelZF.CertificateSymbolCases

/-! Invert both numerical tests on arbitrary inputs. The induction is
over the original code, simultaneously at all arities. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Symbol
open Coding Scan.MP

def Recognizes (x : Nat) :=
  (∀ n, V x n = 1 → ∃ f : Program n, x = program f) ∧
  (∀ n m, C x n = m+1 → ∃ v : Arguments n m, x = args v)

theorem invertComp (p n : Nat) (ih : ∀ y, y < node 3 p → Recognizes y)
    (good : V (node 3 p) n = 1) : ∃ f : Program n, node 3 p = program f := by
  have nz : sndN p ≠ 0 := by
    intro e
    rw [compEmpty _ _ e] at good
    contradiction
  have hp : p ≠ 0 := by intro e; exact nz (by rw [e,sndZero])
  obtain ⟨q,s,rfl⟩ : ∃ q s, p = node q s := ⟨_,_,fields p hp⟩
  rw [sndNode] at nz
  obtain ⟨a,b,rfl⟩ : ∃ a b, s = node a b := ⟨_,_,fields s nz⟩
  rw [compValue] at good
  split at good
  rotate_left
  · exact False.elim (Nat.zero_ne_one good)
  next va =>
    split at good
    rotate_left
    · exact False.elim (Nat.zero_ne_one good)
    next vb =>
      have lt : node a b < node 3 (node q (node a b)) :=
        Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)
      obtain ⟨f,hf⟩ := (ih a (Nat.lt_trans (left_lt_node _ _) lt)).1 q va
      obtain ⟨xs,hx⟩ := (ih b (Nat.lt_trans (right_lt_node _ _) lt)).2 n q vb
      exact ⟨.comp f xs,by rw [hf,hx,program]⟩

theorem invertRec (p n : Nat) (ih : ∀ y, y < node 4 p → Recognizes y)
    (good : V (node 4 p) n = 1) : ∃ f : Program n, node 4 p = program f := by
  cases n with
  | zero => rw [recZero] at good; contradiction
  | succ n =>
    have nz : p ≠ 0 := by intro e; rw [e,recEmpty] at good; contradiction
    obtain ⟨a,b,rfl⟩ : ∃ a b, p = node a b := ⟨_,_,fields p nz⟩
    rw [recValue] at good
    split at good
    rotate_left
    · exact False.elim (Nat.zero_ne_one good)
    next va =>
      split at good
      rotate_left
      · exact False.elim (Nat.zero_ne_one good)
      next vb =>
        have lt := right_lt_node 4 (node a b)
        obtain ⟨f,hf⟩ := (ih a (Nat.lt_trans (left_lt_node _ _) lt)).1 n va
        obtain ⟨g,hg⟩ := (ih b (Nat.lt_trans (right_lt_node _ _) lt)).1 (n+2) vb
        exact ⟨.recNat f g,by rw [hf,hg,program]⟩

theorem invertNode (j p n : Nat) (ih : ∀ y, y < node j p → Recognizes y)
    (good : V (node j p) n = 1) : ∃ f : Program n, node j p = program f := by
  by_cases comp : j = 3
  · subst j; exact invertComp p n ih good
  by_cases recu : j = 4
  · subst j; exact invertRec p n ih good
  rw [nodeV] at good
  simp only [comp,recu,↓reduceIte] at good
  split at good
  next e =>
    subst j
    split at good
    rotate_left
    · exact False.elim (Nat.zero_ne_one good)
    next e => subst p; exact ⟨.zero n,rfl⟩
  next =>
    split at good
    next e =>
      subst j
      split at good
      rotate_left
      · exact False.elim (Nat.zero_ne_one good)
      next e =>
        subst p
        split at good
        rotate_left
        · exact False.elim (Nat.zero_ne_one good)
        next e => subst n; exact ⟨.succ,rfl⟩
    next =>
      split at good
      rotate_left
      · exact False.elim (Nat.zero_ne_one good)
      next e =>
        subst j
        split at good
        rotate_left
        · exact False.elim (Nat.zero_ne_one good)
        next h => exact ⟨.proj ⟨p,h⟩,rfl⟩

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
        exact ⟨.nil,rfl⟩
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
          exact ⟨.cons f xs,by rw [hf,hx,args]⟩

theorem validIff (x n : Nat) :
    valid.eval (Stopping.two x n) = 1 ↔ ∃ f : Program n, x = program f := by
  constructor
  · exact (invert x).1 n
  · rintro ⟨f,rfl⟩; exact forward n f

theorem countIff (x n m : Nat) :
    count.eval (Stopping.two x n) = m+1 ↔ ∃ xs : Arguments n m, x = args xs := by
  constructor
  · exact (invert x).2 n m
  · rintro ⟨xs,rfl⟩; exact forwardArgs xs

end TimeTravelZF.Arithmetic.Certificate.Symbol