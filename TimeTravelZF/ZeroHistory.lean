import TimeTravelZF.ZeroTrip
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}
variable {p q : Game.Board} {s : Game.State} {t : State}

def chunk (p : Game.Board) : Game.Move → List Move
  | .draw x k => moves p x k
  | .trip x z _ w j => [.travel x z w j]

theorem chunk_size (p : Game.Board) (a : Game.Move) :
    1 ≤ (chunk p a).length ∧ (chunk p a).length ≤ 2 := by
  cases a with
  | trip => simp [chunk]
  | draw => simp only [chunk,moves]; split <;> simp

theorem Match.stepOK (h : Match s t) (recOK : s.Recorded) {a : Game.Move} {v : Game.State}
    (ok : Game.step N s a = some v) :
    ∃ u, run 0 (N+1) t (chunk s.now a) = some u ∧ Match v u := by
  cases a with
  | draw => exact h.draw ok
  | trip =>
    obtain ⟨u,hu,r⟩ := h.trip recOK ok
    exact ⟨u,by rw [chunk,run,step,hu]; rfl,r⟩

/-- The old state alone determines the translation, including whether
to emit a descent and the base indices of the successive inserts. -/
def encode (N : Nat) (s : Game.State) : List Game.Move → List Move
  | [] => []
  | a :: l => chunk s.now a ++ encode N ((Game.step N s a).getD s) l

theorem encode_size (N : Nat) (s : Game.State) (l : List Game.Move) :
    l.length ≤ (encode N s l).length ∧ (encode N s l).length ≤ 2*l.length := by
  induction l generalizing s with
  | nil => simp [encode]
  | cons a l ih =>
    rw [encode,List.length_append,List.length_cons]
    have := chunk_size s.now a
    have := ih ((Game.step N s a).getD s)
    omega

theorem encode_append (N : Nat) (s : Game.State) (l r : List Game.Move) :
    ∃ w, encode N s (l ++ r) = encode N s l ++ w := by
  induction l generalizing s with
  | nil => exact ⟨_,rfl⟩
  | cons a l ih =>
    obtain ⟨w,eq⟩ := ih ((Game.step N s a).getD s)
    exact ⟨w,by simp only [List.cons_append,encode,eq,List.append_assoc]⟩

theorem Match.runOK (h : Match s t) (recOK : s.Recorded) {l : List Game.Move} {v : Game.State}
    (ok : Game.run N s l = some v) :
    ∃ u, run 0 (N+1) t (encode N s l) = some u ∧ Match v u := by
  induction l generalizing s t with
  | nil => cases ok; exact ⟨t,rfl,h⟩
  | cons a l ih =>
    obtain ⟨w,hw,hv⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,hu,rel⟩ := h.stepOK recOK hw
    have recW : w.Recorded := recOK.run (moves := [a]) (by rw [Game.run,hw]; rfl)
    obtain ⟨y,hy,last⟩ := ih rel recW hv
    exact ⟨y,by rw [encode,hw,run_append,hu]; exact hy,last⟩

def translate (N : Nat) (l : List Game.Move) := initial :: encode N (Game.seed N) l

theorem simulation {l : List Game.Move} (ok : Game.Legal N l) :
    legal 0 (N+1) (translate N l) = true := by
  obtain ⟨_,v,hv⟩ := ok
  obtain ⟨t,ht,h⟩ := initialOK N
  obtain ⟨u,hu,_⟩ := h.runOK (Game.recorded_run (N := N) (moves := []) rfl) hv
  simp [legal,translate,run,ht,hu]

end TimeTravelZF.Inaccessible.Zero
