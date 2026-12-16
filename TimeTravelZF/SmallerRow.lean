import TimeTravelZF.GraphCall

/-! Read a smaller row from a certified chain. The chain stores the
highest slot first and has one entry per index down through zero. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

variable {N n k i j : Nat} {s : State} {L : Ledger} {check : EntryTest}
  {xs : List Nat} {e : Evidence} {a : Ref} {w : Frame} {t : Num}

theorem Chain.length (c : Chain L s n i xs) : xs.length = n := by
  induction c <;> simp_all

theorem Chain.earlier (c : Chain L s n i xs) (sat : s.now.Saturated) (lt : k < n) :
    ∃ j ys, xs.drop (n-k-1) = j :: ys ∧ Chain L s k j ys ∧ s.now.below j i = true := by
  induction c with
  | zero => omega
  | @next i j n xs tag edge old ih =>
    by_cases eq : k = n
    · subst k
      exact ⟨j,xs,by simp,old,edge⟩
    obtain ⟨l,ys,read,row,path⟩ := ih (by omega)
    refine ⟨l,ys,?_,row,?_⟩
    · rw [show n+1-k-1 = (n-k-1)+1 by omega,List.drop_succ_cons,read]
    · obtain ⟨_,_,g⟩ := sat
      simp only [Board.below,g,List.contains_iff_mem] at path edge ⊢
      exact GraphFacts.down_trans path edge

theorem Valid.rowData (h : Valid N check L s (.row (.val n) a) e) :
    ∃ i xs, a = pt s i ∧ e = .slots (i :: xs) ∧ Chain L s n i xs := by
  cases h with
  | row c => exact ⟨_,_,rfl,rfl,c⟩

theorem rowAt (h : Valid N check L s (onBoard s.now w.rep w.nums (.row t i)) e) :
    ∃ j xs, atRef s w i = pt s j ∧ e = .slots (j :: xs) ∧ Chain L s (t.eval w.nums) j xs := by
  simp only [onBoard,actual,close,Expr.read_values] at h
  exact h.rowData

theorem supplyValue {m r : Evidence} (hj : j < s.now.dots.length)
    (mem : Valid N check L s (.mem (pt s j) (atRef s w i)) m)
    (row : Valid N check L s (.row (.val (t.eval w.nums)) (pt s j)) r) :
    Valid N check L s (onBoard s.now w.rep w.nums (supply t i)) (.witness j (.pair m r)) := by
  apply Valid.ex hj
  rw [actual_ex (key s.now.dots.length s.now.graph.same ∘ w.rep) w.nums _ rfl]
  simp only [actual,close,Expr.read_values]
  exact .conj mem row

def smaller (k : Nat) : Evidence → Option Evidence
  | .slots (i :: xs) => do
    let j :: ys := xs.drop (xs.length-k-1) | none
    return .witness j (.pair (.slots (i :: j :: ys)) (.slots (j :: ys)))
  | _ => none

theorem smaller_correct {a : Num} (sat : s.now.Saturated)
    (h : Valid N check L s (onBoard s.now w.rep w.nums (.row a i)) e)
    (lt : t.eval w.nums < a.eval w.nums) :
    ∃ d, smaller (t.eval w.nums) e = some d ∧
      Valid N check L s (onBoard s.now w.rep w.nums (supply t i)) d := by
  obtain ⟨v,trail,eq,rfl,c⟩ := rowAt h
  obtain ⟨j,ys,read,row,path⟩ := c.earlier sat lt
  refine ⟨.witness j (.pair (.slots (v :: j :: ys)) (.slots (j :: ys))),?_,
    supplyValue row.tag.bound ?_ (.row row)⟩
  · rw [smaller,c.length,read]; rfl
  · rw [eq]
    exact .member row.tag.bound c.tag.bound path (.row c.tag row lt)

end TimeTravelZF.Aux.Replay
