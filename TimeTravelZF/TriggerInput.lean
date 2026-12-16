import TimeTravelZF.InsertCall
import TimeTravelZF.ReplaySeal

/-! The argument of a delayed challenge is interpreted on the restored
board. Opening its existential removes the new set slot from C. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

variable {N v k i : Nat} {s : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {e : Evidence} {w : Frame}
    {A B : Body} {t : Trigger}

def coords (params : List Nat) (i : Nat) := params.getD i 0

theorem Support.coord (h : Support N v k s L C params t)
    (hi : i < params.length) : coords params i < v := by
  rw [coords,List.getD,List.getElem?_eq_getElem hi]
  exact h.early _ (List.getElem_mem hi)

theorem Support.valid (h : Support N v k s L C params t) : v < s.now.dots.length :=
  (List.getElem?_eq_some_iff.mp h.last).choose

theorem takePair (h : Valid N check L s (.conj A B) e) :
    ∃ l r, e = .pair l r ∧ Valid N check L s A l ∧ Valid N check L s B r := by
  cases h with
  | conj a b => exact ⟨_,_,rfl,a,b⟩

theorem takeWitness {D : F} {ρ : Nat → Nat}
    (h : Valid N check L s (onBoard s.now ρ [] D.ex) e) :
    ∃ x d, e = .witness x d ∧ x < s.now.dots.length ∧
      Valid N check L s (onBoard s.now (ZF.push x ρ) [] D) d := by
  have inv {T : Body} (hh : Valid N check L s (.ex T) e) :
      ∃ x d, e = .witness x d ∧ x < s.now.dots.length ∧
        Valid N check L s (T.openObj 0 (point s.now x)) d := by
    cases hh with
    | ex a b => exact ⟨_,_,rfl,a,b⟩
  obtain ⟨x,d,rfl,hx,arg⟩ := inv h
  refine ⟨x,d,rfl,hx,?_⟩
  erw [actual_ex (point s.now ∘ ρ) [] D rfl] at arg
  have eq : ZF.push (point s.now x) (point s.now ∘ ρ) = point s.now ∘ ZF.push x ρ := by
    funext j
    cases j <;> rfl
  rw [eq] at arg
  exact arg

theorem expected_input (s : State) (hr : w.reps = v :: params) (hn : w.nums = [])
    (hh : w.hole = hole C t) :
    w.expected s id = onBoard s.now (ZF.push v (coords params)) [] (hole C t) := by
  have rep : w.rep = ZF.push v (coords params) := by
    funext j
    unfold Frame.rep
    rw [hr]
    cases j <;> rfl
  rw [Frame.expected,rep,hn,hh,Function.id_comp]

def instanceAt (s : State) (x : Nat) (params : List Nat) (C : ZF.Formula) :=
  onBoard s.now (ZF.push x (coords params)) [] (F.embed C)

theorem skipSet (s : State) (x v : Nat) (params : List Nat) (C : ZF.Formula) :
    onBoard s.now (ZF.push x (ZF.push v (coords params))) []
      ((F.embed C).rename (ZF.up Nat.succ)) = instanceAt s x params C := by
  unfold instanceAt onBoard actual
  rw [close_rename]
  congr 1
  funext j
  cases j <;> rfl

theorem left_input (h : Valid N check L s
    (onBoard s.now (ZF.push v (coords params)) [] (hole C .left)) e) :
    ∃ x m d, e = .witness x (.pair m d) ∧ x < s.now.dots.length ∧
      Valid N check L s (.mem (pt s x) (pt s v)) m ∧
      Valid N check L s (.neg (instanceAt s x params C)) d := by
  rw [hole] at h
  obtain ⟨x,a,rfl,hx,val⟩ := takeWitness h
  obtain ⟨m,d,rfl,hm,hd⟩ := takePair val
  refine ⟨x,m,d,rfl,hx,hm,?_⟩
  rw [← skipSet s x v]
  exact hd

theorem right_input (h : Valid N check L s
    (onBoard s.now (ZF.push v (coords params)) [] (hole C .right)) e) :
    ∃ x a y d, e = .witness x (.pair a (.pair y d)) ∧ x < s.now.dots.length ∧
      Valid N check L s (.prec (pt s x) (pt s v)) a ∧
      Valid N check L s (instanceAt s x params C) y ∧
      Valid N check L s (.neg (.mem (pt s x) (pt s v))) d := by
  rw [hole] at h
  obtain ⟨x,a,rfl,hx,val⟩ := takeWitness h
  obtain ⟨p,b,rfl,hp,hb⟩ := takePair val
  obtain ⟨y,d,rfl,hy,hd⟩ := takePair hb
  refine ⟨x,p,y,d,rfl,hx,hp,?_,hd⟩
  rw [← skipSet s x v]
  exact hy

end TimeTravelZF.Aux.Replay.Trigger
