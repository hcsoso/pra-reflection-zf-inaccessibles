import TimeTravelZF.GraphCall

/-! An immutable bit for each birth, shared by every page in the archive.
A point cannot be both an insert and a roof. -/
set_option autoImplicit false
namespace TimeTravelZF.Game

def Classified (r : List Bool) (b : Board) := ∀ d ∈ b.dots, r[d.tick]? = some d.roof

def Coherent (s : State) := ∃ r : List Bool, r.length = s.archive.length ∧
  Classified r s.now ∧ ∀ b ∈ s.archive, Classified r b

variable {s u : State} {N : Nat}

theorem Classified.extend {r : List Bool} {b : Board} (h : Classified r b) (v : Bool) :
    Classified (r ++ [v]) b := by
  intro d hd
  have e := h d hd
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose,e]

theorem Coherent.birth (h : Coherent s) (N : Nat) (base : Option Nat) :
    Coherent (s.birth N base) := by
  obtain ⟨r,len,now,pages⟩ := h
  refine ⟨r ++ [base.isNone],by simp [State.birth,len],?_,?_⟩
  · intro d hd
    simp only [State.birth,List.mem_append,List.mem_singleton] at hd
    rcases hd with old | rfl
    · exact now.extend _ _ old
    · simp [← len]
  · intro b hb
    simp only [State.birth,List.mem_append,List.mem_singleton] at hb
    rcases hb with old | rfl
    · exact (pages _ old).extend _
    · exact now.extend _

theorem Coherent.inserts (h : Coherent s) (N k i : Nat) : Coherent (Game.inserts N k i s) := by
  induction k generalizing s i with
  | zero => exact h
  | succ k ih => exact ih (h.birth N (some i)) _

theorem Coherent.roofs (h : Coherent s) (N k : Nat) : Coherent (Game.roofs N k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih (h.birth N none)

theorem Coherent.step (h : Coherent s) {m : Move} (ok : Game.step N s m = some u) :
    Coherent u := by
  cases m with
  | draw x k =>
    simp only [Game.step,draw,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
    obtain ⟨_,_,_,_,rfl⟩ := ok
    apply Coherent.roofs
    apply Coherent.inserts
    exact h
  | trip x z y t j =>
    obtain ⟨d,rfl⟩ := Regularity.travel_of_trip ok
    obtain ⟨r,len,now,pages⟩ := h
    refine ⟨r,len,?_,pages⟩
    intro e he
    simp only [Travel.out,paste,List.mem_append,List.mem_map] at he
    rcases he with old | ⟨v,hv,rfl⟩
    · exact pages _ (List.mem_of_getElem? d.page) _ old
    · exact now v hv

theorem coherent_run {moves : List Move} (ok : run N (seed N) moves = some u) : Coherent u := by
  have go {s : State} {ms : List Move} (h : Coherent s) (e : run N s ms = some u) :
      Coherent u := by
    induction ms generalizing s with
    | nil => cases e; exact h
    | cons _ _ ih =>
      obtain ⟨_,stepOk,rest⟩ := Option.bind_eq_some_iff.mp e
      exact ih (h.step stepOk) rest
  unfold seed at ok
  apply go _ ok
  apply Coherent.birth
  apply Coherent.birth
  exact ⟨[],rfl,by simp [Classified],by simp⟩

end TimeTravelZF.Game

namespace TimeTravelZF.Aux.Replay
open Game
variable {L : Ledger} {s : State} {N i j : Nat} {moves : List Move} {l k : Label}

theorem Tagged.agrees (hi : Tagged L s i l) (hj : Tagged L s j k)
    (ok : run N (seed N) moves = some s) (eq : pt s i = pt s j) : l = k := by
  have same := pt_same (saturated_run ok) hi.bound hj.bound eq
  obtain ⟨d,hd,_,a⟩ := hi
  obtain ⟨e,he,_,b⟩ := hj
  rw [(recorded_run ok).now.tick_same hd he same] at a
  exact Option.some.inj (Option.some.inj (a.symm.trans b))

theorem Tagged.notRoof (hi : Tagged L s i l) (hj : RoofAt s j)
    (ok : run N (seed N) moves = some s) (eq : pt s i = pt s j) : False := by
  have same := pt_same (saturated_run ok) hi.bound hj.bound eq
  obtain ⟨d,hd,no,_⟩ := hi
  obtain ⟨e,he,yes⟩ := hj
  obtain ⟨_,_,live,_⟩ := coherent_run ok
  have x := live d (List.mem_of_getElem? hd)
  have y := live e (List.mem_of_getElem? he)
  rw [(recorded_run ok).now.tick_same hd he same,no] at x
  rw [yes] at y
  exact Bool.noConfusion (Option.some.inj (x.symm.trans y))

end TimeTravelZF.Aux.Replay
