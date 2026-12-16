import TimeTravelZF.SeparationSkeleton

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Source.Skeleton
open ZF

variable {n d : Nat} {B : Formula}

theorem plug_scope (hn : 1 ≤ n) (sc : B.Scoped (n+1)) {C : Formula}
    (h : C.Scoped (1+d)) : (plug B d C).Scoped (n+d) := by
  induction C generalizing d with
  | eq i j =>
    rw [Formula.scoped_eq] at h
    exact Formula.scoped_rename sc (Selection.fitsSlots (i := i) (r := d) (by omega) (by omega))
  | mem i j => simp only [plug, Formula.scoped_mem] at *; omega
  | neg A ih => exact ih h
  | conj A C ih jh =>
    rw [Formula.scoped_conj] at h
    exact (Formula.scoped_conj ..).mpr ⟨ih h.1,jh h.2⟩
  | ex A ih =>
    rw [Formula.scoped_ex] at h
    exact (Formula.scoped_ex ..).mpr (ih (d := d+1) h)

theorem fits (hn : 1 ≤ n) (sc : B.Scoped (n+1)) {X : F} {m : Nat}
    (h : X.Fits (1+d) m) : (fill B d X).Fits (n+d) m := by
  induction X generalizing d m with
  | eq i j =>
    simp only [F.Fits, F.obj] at h
    exact F.embed_fits (Formula.scoped_rename sc
      (Selection.fitsSlots (i := i) (r := d) (by omega) (by omega))) _
  | neg A ih => exact ih h
  | conj A C ih jh =>
    simp only [F.Fits, F.obj, F.num] at h
    have a := ih (d := d) (m := m) (by unfold F.Fits; omega)
    have c := jh (d := d) (m := m) (by unfold F.Fits; omega)
    simp only [fill, F.Fits, F.obj, F.num] at *
    omega
  | ex A ih =>
    have a := ih (d := d+1) (m := m) (by simp only [F.Fits, F.obj, F.num] at *; omega)
    simp only [fill, F.Fits, F.obj, F.num] at *
    omega
  | exN A ih =>
    have a := ih (d := d) (m := m+1) (by simp only [F.Fits, F.obj, F.num] at *; omega)
    simp only [fill, F.Fits, F.obj, F.num] at *
    omega
  | _ => simp only [fill, F.Fits] at *; omega

def build (B : Formula) : Nat → Tree → Tree
  | d, .clash A => .clash (fill B d A)
  | d, .keep Δ l => .keep (Δ.map (fill B d)) (build B d l)
  | d, .cut A l r => .cut (fill B d A) (build B d l) (build B d r)
  | d, .unpack A C l => .unpack (fill B d A) (fill B d C) (build B d l)
  | d, .split A C l r => .split (fill B d A) (fill B d C) (build B d l) (build B d r)
  | d, .doubleNeg A l => .doubleNeg (fill B d A) (build B d l)
  | d, .witness A l => .witness (fill B (d+1) A) (build B (d+1) l)
  | d, .instanceAt A i l => .instanceAt (fill B (d+1) A) i (build B d l)
  | d, .insertFailures i b C => .insertFailures i b (plug B (d+1) C)
  | _, t => t

theorem check {t : Tree} {Γ : Ctx} (hn : 1 ≤ n) (sc : B.Scoped (n+1))
    (frag : allowed t = true) (ok : t.check (1+d) 0 Γ = true) :
    (build B d t).check (n+d) 0 (Γ.map (fill B d)) = true := by
  have mem {Δ : Ctx} {e : Nat} {X : F} (h : X ∈ Δ) :
      fill B e X ∈ Δ.map (fill B e) := List.mem_map_of_mem h
  induction t generalizing d Γ <;> simp only [allowed, Bool.and_eq_true] at frag <;>
    try contradiction
  all_goals simp only [build, Tree.check, Bool.and_eq_true, decide_eq_true_eq,
    selectable_iff, containsAt_iff] at ok ⊢
  case clash => exact ⟨mem ok.1,mem ok.2⟩
  case keep Δ l ih =>
    refine ⟨?_,ih frag ok.2⟩
    intro X h
    obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp h
    exact mem (ok.1 _ hy)
  case cut A l r ih jh =>
    exact ⟨⟨fits hn sc ok.1.1,ih frag.1 ok.1.2⟩,jh frag.2 ok.2⟩
  case unpack A C l ih => exact ⟨mem ok.1,ih frag ok.2⟩
  case split A C l r ih jh => exact ⟨⟨mem ok.1.1,ih frag.1 ok.1.2⟩,jh frag.2 ok.2⟩
  case doubleNeg A l ih => exact ⟨mem ok.1,ih frag ok.2⟩
  case witness A l ih =>
    have child := ih (d := d+1) frag ok.2
    rw [List.map_cons, lift] at child
    exact ⟨mem ok.1,child⟩
  case instanceAt A i l ih =>
    have child := ih frag ok.2
    rw [List.map_cons, fill, inst] at child
    exact ⟨⟨by omega,mem ok.1.2⟩,child⟩
  case trans => exact ⟨⟨mem ok.1.1,mem ok.1.2⟩,mem ok.2⟩
  case edge => exact ⟨mem ok.1,mem ok.2⟩
  case commonRoof => exact mem ok
  case insertFailures i b C =>
    have bad := mem (e := d) ok.2
    rw [fill, insert] at bad
    exact ⟨⟨⟨plug_scope (d := d+1) hn sc ok.1.1.1,mem ok.1.1.2⟩,mem ok.1.2⟩,bad⟩

theorem raw_check (hn : 1 ≤ n) (sc : B.Scoped (n+1)) :
    (build B 0 raw.erase).check n 0 [(separation 0 B).neg] = true := by
  have h := check (d := 0) hn sc raw_allowed raw.checked
  rw [List.map_cons, fill, root] at h
  exact h

end TimeTravelZF.Aux.Replay.Numeric.Source.Skeleton
