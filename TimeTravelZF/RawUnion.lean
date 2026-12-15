import TimeTravelZF.InterpretedPairs

/-! A raw union is a separation on a transitive envelope. In the reverse
direction its two membership steps require two applications of closure. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

namespace Der
variable {n m v : Nat} {Γ : Ctx}

def withSeparated {B : ZF.Formula} (hv : v < n) (sc : B.Scoped (n+1))
    (next : Der (n+1) m (exactMembers (test v B) :: Γ.map lift)) : Der n m Γ := by
  refine cut (Relation.fitSep sc hv) ?_ (separate hv sc (List.mem_cons_self ..))
  apply witness (A := exactMembers (test v B)) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  rcases List.mem_cons.mp hx with rfl | old
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ old)

end Der
namespace Union
open Der

def chain (z a : Nat) := ex (conj (mem 0 (a+1)) (mem (z+1) 0))
def law (s v a : Nat) := all ((mem 0 (s+1)).iff (conj (mem 0 (v+1)) (chain 0 (a+1))))

variable {n m z y a s v : Nat} {Γ : Ctx}

theorem tail {A B C : F} (a : A ∈ Γ) : A ∈ B :: C :: Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ a)

def take (hz : z < n) (h : law s v a ∈ Γ) (member : mem z s ∈ Γ)
    (next : Der (n+1) m (mem 0 (a+1) :: mem (z+1) 0 :: Γ.map lift)) : Der n m Γ := by
  unfold law at h
  apply useAll hz h
  apply useIff (A := mem z s) (B := conj (mem z v) (chain z a))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ member)
  apply unpack (List.mem_cons_self ..)
  apply openBoth (A := mem 0 (a+1)) (B := mem (z+1) 0)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine keep ?_ next
  intro X hx
  simp only [List.map_cons, List.mem_cons] at hx ⊢
  rcases hx with rfl | rfl | old
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · simp [old]

def put (hz : z < n) (hy : y < n) (ha : a < n) (hv : v < n)
    (h : law s v a ∈ Γ) (closed : closedUnderMembers v ∈ Γ) (root : mem a v ∈ Γ)
    (outer : mem y a ∈ Γ) (inner : mem z y ∈ Γ) (bad : (mem z s).neg ∈ Γ) :
    Der n m Γ := by
  apply assertMem hy hv
  · exact inside ha hy (List.mem_cons_of_mem _ closed) (List.mem_cons_of_mem _ root)
      (List.mem_cons_of_mem _ outer) (List.mem_cons_self ..)
  apply assertMem hz hv
  · exact inside hy hz (tail closed) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (tail inner) (List.mem_cons_self ..)
  unfold law at h
  apply useAll hz (tail h)
  apply unpack (A := (mem z s).imp (conj (mem z v) (chain z a)))
    (B := (conj (mem z v) (chain z a)).imp (mem z s)) (List.mem_cons_self ..)
  apply split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · apply split (List.mem_cons_self ..)
    · exact clash (A := mem z v) (by simp) (List.mem_cons_self ..)
    apply instanceAt (A := conj (mem 0 (a+1)) (mem (z+1) 0)) hy (List.mem_cons_self ..)
    apply split (A := mem y a) (B := mem z y) (List.mem_cons_self ..)
    · exact clash (A := mem y a) (by simp [outer]) (List.mem_cons_self ..)
    · exact clash (A := mem z y) (by simp [inner]) (List.mem_cons_self ..)
  · exact clash (A := (mem z s).neg) (by simp [bad]) (List.mem_cons_self ..)

def choose (ha : a < n)
    (next : Der (n+2) m (law 0 1 (a+2) :: mem (a+2) 1 :: closedUnderMembers 1 ::
      (Γ.map lift).map lift)) : Der n m Γ := by
  apply withEnvelope ha ha
  have sc : (ZF.Formula.ex (.conj (.mem 0 (a+3)) (.mem 1 0))).Scoped (n+1+1) := by
    simp [ha]
  apply withSeparated (Nat.succ_pos _) sc
  refine keep ?_ next
  intro X hx
  simp only [List.mem_cons, List.map_cons] at hx ⊢
  rcases hx with rfl | rfl | rfl | old
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr old)))

end Union
end TimeTravelZF.Aux
