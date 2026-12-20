import TimeTravelZF.CertificateFormula

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Sentence
open Program Stopping Coding Indexed Scan.MP PRLogic

def Recognizes (x : Nat) := ∀ n, V x n = 1 → ∃ A : Formula n, x = formula A

theorem twoHits {x y : Nat} (e : (if x = 1 then (if y = 1 then 1 else 0) else 0) = 1) :
    x = 1 ∧ y = 1 := by split at e <;> simp_all

theorem invertEq (p n : Nat) (hit : equality.eval (argsAt (node 1 p) n) = 1) :
    ∃ A : Formula n, node 1 p = formula A := by
  have live : p ≠ 0 := by
    intro e; subst p; rw [equality,binaryValue] at hit
    exact Nat.zero_ne_one hit
  obtain ⟨a,b,rfl⟩ : ∃ a b, p = node a b := ⟨_,_,fields p live⟩
  rw [atomValue] at hit
  obtain ⟨l,r⟩ := twoHits hit
  obtain ⟨x,rfl⟩ := (Expression.invert _).1 n l
  obtain ⟨y,rfl⟩ := (Expression.invert _).1 n r
  exact ⟨.eq x y,rfl⟩

theorem invertConn (i p n : Nat) (ih : ∀ y, y < node i p → Recognizes y)
    (hit : connective.eval (argsAt (node i p) n) = 1) :
    ∃ A B : Formula n, p = node (formula A) (formula B) := by
  have live : p ≠ 0 := by
    intro e; subst p; rw [connective,binaryValue] at hit
    exact Nat.zero_ne_one hit
  obtain ⟨a,b,rfl⟩ : ∃ a b, p = node a b := ⟨_,_,fields p live⟩
  rw [connValue] at hit
  obtain ⟨l,r⟩ := twoHits hit
  obtain ⟨A,rfl⟩ := ih a (Nat.lt_trans (left_lt_node _ _) (right_lt_node _ _)) n l
  obtain ⟨B,rfl⟩ := ih b (Nat.lt_trans (right_lt_node _ _) (right_lt_node _ _)) n r
  exact ⟨A,B,rfl⟩

theorem invert (x : Nat) : Recognizes x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro n hit
    have live : x ≠ 0 := by intro e; rw [e,zero] at hit; contradiction
    obtain ⟨i,p,rfl⟩ : ∃ i p, x = node i p := ⟨_,_,fields x live⟩
    rw [nodeV] at hit
    split at hit
    next e =>
      subst i
      split at hit
      next ep => subst p; exact ⟨.falsum,rfl⟩
      next => contradiction
    next =>
      split at hit
      next e => subst i; exact invertEq p n hit
      next =>
        split at hit
        next e =>
          subst i
          obtain ⟨A,B,rfl⟩ := invertConn 2 p n ih hit
          exact ⟨.conj A B,rfl⟩
        next =>
          split at hit
          next e =>
            subst i
            obtain ⟨A,B,rfl⟩ := invertConn 3 p n ih hit
            exact ⟨.imp A B,rfl⟩
          next =>
            split at hit
            next e =>
              subst i
              obtain ⟨A,rfl⟩ := ih p (right_lt_node _ _) (n+1) hit
              exact ⟨.all A,rfl⟩
            next =>
              split at hit
              next e =>
                subst i
                obtain ⟨A,rfl⟩ := ih p (right_lt_node _ _) (n+1) hit
                exact ⟨.ex A,rfl⟩
              next => contradiction

theorem validIff (x n : Nat) :
    valid.eval (two x n) = 1 ↔ ∃ A : Formula n, x = formula A := by
  constructor
  · exact invert x n
  · rintro ⟨A,rfl⟩; exact forward A

end TimeTravelZF.Arithmetic.Certificate.Sentence