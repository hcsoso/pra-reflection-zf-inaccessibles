import TimeTravelZF.AuxTree
import TimeTravelZF.ReplayPositive

/-! Number the cut continuations in preorder. The subtable for a
positive child starts immediately after its row, including when that
child contains no further cut. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay

structure Site where
  n : Nat
  m : Nat
  hole : F
  ctx : Ctx
  child : Tree

def height : Tree → Nat
  | .cut _ l r | .split _ _ l r => max (height l) (height r) + 1
  | .keep _ l | .unpack _ _ l | .doubleNeg _ l | .witness _ l | .witnessN _ l
  | .instanceAt _ _ l | .instanceN _ _ l => height l + 1
  | _ => 0

def Site.signature (p : Site) : Signature :=
  ⟨p.hole,p.ctx,height p.child,p.n,p.m⟩

def sites : Tree → Nat → Nat → Ctx → List Site
  | .keep Δ l,n,m,_ => sites l n m Δ
  | .cut A l r,n,m,Γ =>
    ⟨n,m,A,Γ,l⟩ :: (sites l n m (A :: Γ) ++ sites r n m (A.neg :: Γ))
  | .unpack A B l,n,m,Γ => sites l n m (A :: B :: Γ)
  | .split A B l r,n,m,Γ => sites l n m (A.neg :: Γ) ++ sites r n m (B.neg :: Γ)
  | .doubleNeg A l,n,m,Γ => sites l n m (A :: Γ)
  | .witness A l,n,m,Γ => sites l (n+1) m (A :: Γ.map F.lift)
  | .witnessN A l,n,m,Γ => sites l n (m+1) (A :: Γ.map F.liftN)
  | .instanceAt A i l,n,m,Γ => sites l n m ((A.inst i).neg :: Γ)
  | .instanceN A t l,n,m,Γ => sites l n m ((A.instN t).neg :: Γ)
  | _,_,_,_ => []

def Site.sub (p : Site) := sites p.child p.n p.m (p.hole :: p.ctx)
def Site.checked (p : Site) := p.child.check p.n p.m (p.hole :: p.ctx) = true

def Ordered (P : List Site) := ∀ (i : Nat) (p : Site), P[i]? = some p →
  p.checked ∧ ∃ a b : List Site, a.length = i ∧ P = a ++ p :: (p.sub ++ b)

variable {P Q : List Site} {n m : Nat} {Γ : Ctx}

theorem Ordered.nil : Ordered [] := by simp [Ordered]

theorem Ordered.append (hp : Ordered P) (hq : Ordered Q) : Ordered (P ++ Q) := by
  intro i p h
  by_cases lt : i < P.length
  · rw [List.getElem?_append_left lt] at h
    obtain ⟨ok,a,b,len,eq⟩ := hp i p h
    exact ⟨ok,a,b ++ Q,len,by rw [eq]; simp⟩
  · rw [List.getElem?_append_right (by omega)] at h
    obtain ⟨ok,a,b,len,eq⟩ := hq _ p h
    exact ⟨ok,P ++ a,b,by rw [List.length_append]; omega,by rw [eq,List.append_assoc]⟩

theorem Ordered.cons (p : Site) (ok : p.checked) (l : Ordered p.sub) (r : Ordered Q) :
    Ordered (p :: (p.sub ++ Q)) := by
  intro i t h
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero,Option.some.injEq] at h
    subst t
    exact ⟨ok,[],Q,rfl,rfl⟩
  | succ i =>
    obtain ⟨good,a,b,len,eq⟩ := l.append r i t h
    exact ⟨good,p :: a,b,by simp [len],by rw [eq]; rfl⟩

theorem sites_ordered (t : Tree) (h : t.check n m Γ = true) : Ordered (sites t n m Γ) := by
  induction t generalizing n m Γ <;>
    simp only [Tree.check,Bool.and_eq_true] at h <;> simp only [sites] <;> try exact Ordered.nil
  case cut A l r left right =>
    exact Ordered.cons ⟨n,m,A,Γ,l⟩ h.1.2 (left h.1.2) (right h.2)
  case split A B l r left right => exact (left h.1.2).append (right h.2)
  all_goals apply_assumption <;> exact h.2

def budgetFor (P : List Site) : Nat :=
  P.foldr (fun p bound => max (sourceGrade p.hole+1) bound) 1

theorem budgetFor_mem {p : Site} (h : p ∈ P) : sourceGrade p.hole+1 ≤ budgetFor P := by
  induction P with
  | nil => cases h
  | cons a P ih =>
    change _ ≤ max (sourceGrade a.hole+1) (budgetFor P)
    rcases List.mem_cons.mp h with rfl | e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

end TimeTravelZF.Aux.Replay
