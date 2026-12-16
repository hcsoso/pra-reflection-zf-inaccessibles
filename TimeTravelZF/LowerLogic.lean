import TimeTravelZF.ReplayOpening

/-! Lower negative logical inferences to choices, keeping a terminal
certificate for the call on the all-positive branch. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay

def lower : Tree → Ctx → Tree
  | .keep Δ l,_ => .keep Δ (lower l Δ)
  | .cut A l r,Γ => .cut A (lower l (A :: Γ)) (lower r (A.neg :: Γ))
  | .unpack A B l,Γ => .unpack A B (lower l (A :: B :: Γ))
  | .split A B l r,Γ =>
    .cut A (.cut B (.split A B (.clash A) (.clash B))
      (.keep (B.neg :: Γ) (lower r (B.neg :: Γ)))) (lower l (A.neg :: Γ))
  | .doubleNeg A l,Γ => .cut A (lower l (A :: Γ)) (.clash A.neg)
  | .witness A l,Γ => .witness A (lower l (A :: Γ.map F.lift))
  | .witnessN A l,Γ => .witnessN A (lower l (A :: Γ.map F.liftN))
  | .instanceAt A i l,Γ =>
    .cut (A.inst i) (.instanceAt A i (.clash (A.inst i))) (lower l ((A.inst i).neg :: Γ))
  | .instanceN A t l,Γ =>
    .cut (A.instN t) (.instanceN A t (.clash (A.instN t))) (lower l ((A.instN t).neg :: Γ))
  | t,_ => t

def Normal : Tree → Ctx → Prop
  | .keep Δ l,_ => Normal l Δ
  | .cut A l r,Γ => Normal l (A :: Γ) ∧ Normal r (A.neg :: Γ)
  | .unpack A B l,Γ => Normal l (A :: B :: Γ)
  | .witness A l,Γ => Normal l (A :: Γ.map F.lift)
  | .witnessN A l,Γ => Normal l (A :: Γ.map F.liftN)
  | .split A B l r,Γ => A ∈ Γ ∧ B ∈ Γ ∧ l = .clash A ∧ r = .clash B
  | .instanceAt A i l,Γ => A.inst i ∈ Γ ∧ l = .clash (A.inst i)
  | .instanceN A t l,Γ => A.instN t ∈ Γ ∧ l = .clash (A.instN t)
  | .doubleNeg ..,_ => False
  | _,_ => True

variable {n m : Nat} {Γ : Ctx} {t : Tree}

theorem lower_normal (t : Tree) (Γ : Ctx) : Normal (lower t Γ) Γ := by
  induction t generalizing Γ <;> simp [lower,Normal, *]

theorem normal_sites (h : Normal t Γ) (n m : Nat) :
    ∀ p ∈ sites t n m Γ, Normal p.child (p.hole :: p.ctx) := by
  induction t generalizing n m Γ <;> simp only [Normal] at h <;>
    simp only [sites] <;> try simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  case cut A l r left right =>
    intro p hp
    rw [List.mem_cons,List.mem_append] at hp
    rcases hp with rfl | e | e
    · exact h.1
    · exact left h.1 n m p e
    · exact right h.2 n m p e
  case split => rw [h.2.2.1,h.2.2.2]; simp [sites]
  case instanceAt | instanceN => rw [h.2]; simp [sites]
  all_goals first | simp | apply_assumption <;> assumption

theorem lower_checked (checked : t.check n m Γ = true) (scope : Scoped n m Γ) :
    (lower t Γ).check n m Γ = true := by
  induction t generalizing n m Γ <;>
    simp only [lower,Tree.check,Bool.and_eq_true,containsAt_iff,decide_eq_true_eq,
      selectable_iff] at checked ⊢ <;> try exact checked
  case keep Δ l ih =>
    exact ⟨checked.1,ih checked.2 (fun B mem => scope _ (checked.1 B mem))⟩
  case cut A l r left right =>
    exact ⟨⟨checked.1.1,left checked.1.2 (scope.cons checked.1.1)⟩,
      right checked.2 (scope.cons checked.1.1)⟩
  case unpack A B l ih =>
    have fit := scope _ checked.1
    simp only [F.Fits,F.obj,F.num,Nat.max_le] at fit
    exact ⟨checked.1,ih checked.2 ((scope.cons (A := B) ⟨fit.1.2,fit.2.2⟩).cons
      ⟨fit.1.1,fit.2.1⟩)⟩
  case split A B l r left right =>
    have fit := scope _ checked.1.1
    simp only [F.Fits,F.obj,F.num,Nat.max_le] at fit
    have fa : A.Fits n m := ⟨fit.1.1,fit.2.1⟩
    have fb : B.Fits n m := ⟨fit.1.2,fit.2.2⟩
    refine ⟨⟨fa,⟨⟨fb,?_⟩,?_,right checked.2 (scope.cons fb)⟩⟩,
      left checked.1.2 (scope.cons fa)⟩
    · simp [checked.1.1]
    · intro D mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)
  case doubleNeg A l ih =>
    have fa : A.Fits n m := scope A.neg.neg checked.1
    exact ⟨⟨fa,ih checked.2 (scope.cons fa)⟩,List.mem_cons_self ..,List.mem_cons_of_mem _ checked.1⟩
  case witness A l ih =>
    have fit := scope _ checked.1
    simp only [F.Fits,F.obj,F.num] at fit
    exact ⟨checked.1,ih checked.2 (scope.liftObj.cons ⟨by omega,fit.2⟩)⟩
  case witnessN A l ih =>
    have fit := scope _ checked.1
    simp only [F.Fits,F.obj,F.num] at fit
    exact ⟨checked.1,ih checked.2 (scope.liftNum.cons ⟨fit.1,by omega⟩)⟩
  case instanceAt A i l ih =>
    have fit := fitsObjOpen (A := A) (m := m) (scope A.ex.neg checked.1.2) checked.1.1
    refine ⟨⟨fit,⟨checked.1.1,List.mem_cons_of_mem _ checked.1.2⟩,?_⟩,
      ih checked.2 (scope.cons fit)⟩
    simp
  case instanceN A u l ih =>
    have fit := fitsNumOpen (A := A) (n := n) (scope A.exN.neg checked.1.2) checked.1.1
    refine ⟨⟨fit,⟨checked.1.1,List.mem_cons_of_mem _ checked.1.2⟩,?_⟩,
      ih checked.2 (scope.cons fit)⟩
    simp

end TimeTravelZF.Aux.Replay
