import TimeTravelZF.Archive
import TimeTravelZF.InaccessibleTicks
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}

/-- On boards of the simulation every old companion test has a physical mark.
No identification of points is used in this assertion. -/
structure Covers (a : List Game.Dot) (g : Dots.Edges) : Prop where
  earlier : ∀ ⦃i : Nat⦄ ⦃d : Game.Dot⦄, a[i]? = some d → ∀ v ∈ d.hist, v < i
  marked : ∀ ⦃x z k m⦄, a[x]? = some k → a[z]? = some m →
    companion x k m = true → (x,z) ∈ g

theorem empty : Covers [] [] := by constructor <;> simp

theorem Covers.add (h : Covers a g) (hist : d.hist = List.range a.length)
    (mark : d.roof = true → 0 < a.length → (a.length-1,a.length) ∈ f) :
    Covers (a ++ [d]) (g ++ f) := by
  have last : ∀ {i : Nat} {v : Game.Dot}, (a ++ [d])[i]? = some v → ¬ i < a.length →
      i = a.length ∧ v = d := by
    intro i v hv ge
    have len := (List.getElem?_eq_some_iff.mp hv).choose
    simp only [List.length_append,List.length_singleton] at len
    have eq : i = a.length := by omega
    subst i
    simp at hv
    exact ⟨rfl,hv.symm⟩
  have earlier : ∀ ⦃i : Nat⦄ ⦃v : Game.Dot⦄, (a ++ [d])[i]? = some v → ∀ y ∈ v.hist, y < i := by
    intro i v hv y hy
    by_cases lt : i < a.length
    · rw [List.getElem?_append_left lt] at hv
      exact h.earlier hv y hy
    obtain ⟨rfl,rfl⟩ := last hv lt
    rw [hist] at hy
    exact List.mem_range.mp hy
  refine ⟨earlier,?_⟩
  intro x z k m hx hz ok
  obtain ⟨roof,eq⟩ := companion_iff _ _ _ |>.mp ok
  have xz := earlier hz x ((eq x).mpr (.inr rfl))
  by_cases lt : z < a.length
  · rw [List.getElem?_append_left lt] at hz
    rw [List.getElem?_append_left (Nat.lt_trans xz lt)] at hx
    exact List.mem_append_left _ (h.marked hx hz ok)
  obtain ⟨rfl,rfl⟩ := last hz lt
  have mem : a.length-1 ∈ m.hist := by rw [hist,List.mem_range]; omega
  have key : x = a.length-1 := by
    rcases (eq _).mp mem with old | e
    · have := earlier hx _ old
      omega
    · exact e.symm
  rw [key]
  exact List.mem_append_right _ (mark roof (by omega))

theorem pull {cap shift : Nat}
    (h : companion (shift+x) (k.carry shift cap) (m.carry shift cap) = true) :
    companion x k m = true := by
  obtain ⟨r,eq⟩ := (companion_iff _ _ _).mp h
  refine (companion_iff _ _ _).mpr ⟨r,fun v => ?_⟩
  simpa [Game.Dot.carry,List.mem_map,Nat.add_left_cancel_iff] using eq (shift+v)

theorem Covers.paste (l : Covers a g) (r : Covers b f) (cap : Nat) :
    Covers (a ++ b.map (Game.Dot.carry a.length cap)) (g ++ edgesAt 0 a.length f) := by
  have back : ∀ {i : Nat} {d : Game.Dot}, (a ++ b.map (Game.Dot.carry a.length cap))[i]? = some d →
      ¬ i < a.length → ∃ j v, b[j]? = some v ∧ i = a.length+j ∧ d = v.carry a.length cap := by
    intro i d hd ge
    rw [List.getElem?_append_right (by omega : a.length ≤ i),List.getElem?_map] at hd
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨_,v,hv,by omega,rfl⟩
  constructor
  · intro i d hd v hv
    by_cases lt : i < a.length
    · rw [List.getElem?_append_left lt] at hd
      exact l.earlier hd v hv
    obtain ⟨j,w,hw,rfl,rfl⟩ := back hd lt
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact Nat.add_lt_add_left (r.earlier hw u hu) _
  · intro x z k m hx hz ok
    have mem := ((companion_iff _ _ _).mp ok).2 x |>.mpr (.inr rfl)
    by_cases lt : z < a.length
    · rw [List.getElem?_append_left lt] at hz
      rw [List.getElem?_append_left (Nat.lt_trans (l.earlier hz _ mem) lt)] at hx
      exact List.mem_append_left _ (l.marked hx hz ok)
    obtain ⟨j,w,hw,rfl,rfl⟩ := back hz lt
    obtain ⟨y,_,he⟩ := List.mem_map.mp mem
    change a.length + y = x at he
    obtain ⟨i,v,hv,rfl,rfl⟩ := back hx (by omega)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),r.marked hv hw (pull ok),by simp [right]⟩)

end TimeTravelZF.Inaccessible.Zero
