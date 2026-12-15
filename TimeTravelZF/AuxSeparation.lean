import TimeTravelZF.AuxBounds

/-! Pure Separation from the single construction scheme (2). -/
set_option autoImplicit false

namespace TimeTravelZF.Aux
open F

def test (i : Nat) (B : ZF.Formula) := ZF.Formula.conj (.mem 0 (i+1)) B
def separation (i : Nat) (B : ZF.Formula) := ex (exactMembers (test i B))

namespace Der
variable {n m i b : Nat} {Γ : Ctx} {B : ZF.Formula}

/-- In the fresh comparison context [u,p,...], u ∈ a implies u ◁ p. -/
private def exactTest (hi : i < n) (ap : prec (i+1) 0 ∈ Γ)
    (h : law (test i B) ∈ Γ) (bad : (exactMembers (test i B)).neg ∈ Γ) :
    Der (n+1) m Γ := by
  unfold law at h
  unfold exactMembers at bad
  apply compareAll h bad
  apply trim (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  apply unpack (A := mem 0 (i+2)) (B := (embed B).rename (ZF.up Nat.succ))
    (List.mem_cons_self ..)
  have old : prec (i+2) 1 ∈ Γ.map lift := List.mem_map_of_mem (f := lift) ap
  refine memberBelow (i := i+2) (p := 1) (by omega) (List.mem_cons_self ..) ?_ ?_
  · simp [old]
  · simp

def separationUnder (hi : i < n) (hb : b < n) (sc : B.Scoped (n+1))
    (r : roof b ∈ Γ) (ab : prec i b ∈ Γ) (bad : (separation i B).neg ∈ Γ) :
    Der n m Γ := by
  have ok : (test i B).Scoped (n+1) := by simp [test, hi, sc]
  apply withInsert hi hb ok r ab
  have deny : (ex ((exactMembers (test i B)).rename (ZF.up Nat.succ))).neg ∈ Γ.map lift :=
    List.mem_map_of_mem (f := lift) bad
  apply instanceAt (Nat.succ_pos n)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny)))
  rw [cancel]
  exact exactTest hi (by simp) (by simp) (List.mem_cons_self ..)

private theorem liftSeparation (i : Nat) (B : ZF.Formula) :
    (separation i B).lift = separation (i+1) (B.rename (ZF.up Nat.succ)) := by
  have e : ZF.up (ZF.up Nat.succ) ∘ ZF.up Nat.succ =
      ZF.up Nat.succ ∘ ZF.up Nat.succ := by
    funext k
    cases k <;> rfl
  simp only [separation, test, exactMembers, all, F.iff, imp, lift, rename, embed,
    ← embed_rename, rename_comp, e]
  <;> rfl

/-- B may contain every parameter in the original context, with no
requirement that those parameters be members of the chosen roof. -/
def separate (hi : i < n) (sc : B.Scoped (n+1)) (bad : (separation i B).neg ∈ Γ) :
    Der n m Γ := by
  apply withRoof hi
  have ok : (B.rename (ZF.up Nat.succ)).Scoped (n+2) := by
    apply ZF.Formula.scoped_rename sc
    intro k hk
    cases k with
    | zero => exact Nat.succ_pos _
    | succ k => exact Nat.succ_lt_succ hk
  have deny : (separation i B).lift.neg ∈ Γ.map lift := List.mem_map_of_mem (f := lift) bad
  rw [liftSeparation] at deny
  exact separationUnder (Nat.succ_lt_succ hi) (Nat.succ_pos _) ok
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ deny))

end Der
end TimeTravelZF.Aux
