import TimeTravelZF.InterpretedRegularity

/-! Equation (3) chooses one collecting set. Its use at a later input
requires a raw domain member and a witness to the pure matrix.
Both matrix arguments can change while the parameters remain fixed. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.Collection
open F Der TimeTravelZF.Aux.Relation

def hit (C : ZF.Formula) (q x r : Nat) :=
  ex (conj (mem 0 (q+1)) (atPair C (x+1) 0 (r+1)))

def bound (C : ZF.Formula) (q a r : Nat) :=
  (ex (conj (mem 0 (a+1))
    (conj (ex (atPair C 1 0 (r+2))) (hit C (q+1) 0 (r+1)).neg))).neg

variable {n m a q r x y : Nat} {C : ZF.Formula} {Γ : Ctx}

theorem liftBound (C : ZF.Formula) (q a r : Nat) :
    (bound C q a r).lift = bound C (q+1) (a+1) (r+1) := by
  have e : ZF.up (ZF.up Nat.succ) ∘ args 1 0 (r+2) = args 1 0 (r+3) := by
    funext k
    match k with | 0 | 1 | _+2 => rfl
  simp only [bound, hit, lift, rename, atPair, embed_rename, ZF.Formula.rename_comp, e]
  rfl

theorem fits (ha : a < n) (sc : C.Scoped (n+2)) : (collect a C).Fits n m := by
  have ok : (C.rename (args 1 0 3)).Scoped (n+3) := by
    apply ZF.Formula.scoped_rename sc
    intro k hk
    match k with
    | 0 => change 1 < _; omega
    | 1 => exact Nat.succ_pos _
    | k+2 => change k+3 < _; omega
  have h := embed_fits ok m
  simp only [collect, atPair, Fits, num, obj] at h ⊢
  omega

def choose (ha : a < n) (sc : C.Scoped (n+2))
    (next : Der (n+1) m (bound C 0 (a+1) 1 :: Γ.map lift)) : Der n m Γ := by
  refine cut (fits ha sc) ?_ (collection ha sc (List.mem_cons_self ..))
  apply witness (A := bound C 0 (a+1) 1) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx
  exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun h => List.mem_cons_of_mem _ h))

theorem instantiate (C : ZF.Formula) (x a q r : Nat) :
    (conj (mem 0 (a+1)) (conj (ex (atPair C 1 0 (r+2))) (hit C (q+1) 0 (r+1)).neg)).inst x =
    conj (mem x a) (conj (ex (atPair C (x+1) 0 (r+1))) (hit C q x r).neg) := by
  have e : ZF.up (ZF.push x id) ∘ args 1 0 (r+2) = args (x+1) 0 (r+1) := by
    funext k
    match k with | 0 | 1 | _+2 => rfl
  simp only [hit, inst, rename, atPair, embed_rename, ZF.Formula.rename_comp, e]
  rfl

theorem instantiateOutput (C : ZF.Formula) (x y r : Nat) :
    (atPair C (x+1) 0 (r+1)).inst y = atPair C x y r := by
  have e : ZF.push y id ∘ args (x+1) 0 (r+1) = args x y r := by
    funext k
    match k with | 0 | 1 | _+2 => rfl
  rw [inst, atPair, embed_rename, ZF.Formula.rename_comp, e]
  rfl

def lookup (hx : x < n) (hy : y < n) (h : bound C q a r ∈ Γ)
    (raw : mem x a ∈ Γ) (yes : atPair C x y r ∈ Γ)
    (next : Der (n+1) m (mem 0 (q+1) :: atPair C (x+1) 0 (r+1) :: Γ.map lift)) :
    Der n m Γ := by
  unfold bound at h
  apply instanceAt hx h
  rw [instantiate]
  apply split (List.mem_cons_self ..)
  · exact clash (A := mem x a) (by simp [raw]) (List.mem_cons_self ..)
  apply split (List.mem_cons_self ..)
  · apply instanceAt hy (List.mem_cons_self ..)
    rw [instantiateOutput]
    exact clash (A := atPair C x y r) (by simp [yes]) (List.mem_cons_self ..)
  apply doubleNeg (List.mem_cons_self ..)
  apply openBoth (A := mem 0 (q+1)) (B := atPair C (x+1) 0 (r+1)) (List.mem_cons_self ..)
  refine keep ?_ next
  intro X hx'
  simp only [List.map_cons, List.mem_cons] at hx' ⊢
  rcases hx' with rfl | rfl | old
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · simp [old]

end TimeTravelZF.Aux.Collection
