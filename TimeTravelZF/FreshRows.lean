import TimeTravelZF.FreshBirth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

def rowLabels (L : Ledger) (tick : Nat) : Nat → Ledger
  | 0 => stamp L tick (.row 0)
  | n+1 => stamp (rowLabels L tick n) (tick+(n+1)) (.row (n+1))

def trail (first : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (first+n) :: trail first n

variable {L : Ledger} {s u : State} {N x w n y : Nat}

theorem rows_extend (L : Ledger) (tick n : Nat) : Extends L (rowLabels L tick n) := by
  induction n with
  | zero => exact stamp_ext _ _ _
  | succ _ ih => exact ih.trans (stamp_ext _ _ _)

theorem rows_length {tick : Nat} (le : L.length ≤ tick) (n : Nat) :
    (rowLabels L tick n).length = tick+(n+1) := by
  induction n with
  | zero => exact stamp_length le _
  | succ n ih => exact stamp_length (Nat.le_of_eq ih) _

theorem buildRows (N n : Nat) (le : L.length ≤ s.archive.length)
    (roof : RoofAt s w) (edge : s.now.below x w = true) :
    let u := inserts N (n+1) x s
    let i := s.now.dots.length+n
    Chain (rowLabels L s.archive.length n) u n i (trail s.now.dots.length n) ∧
      RoofAt u w ∧ u.now.below i w = true := by
  induction n with
  | zero =>
    exact ⟨.zero (new_tag le N x (.row 0)),roof.carry (birth_pass N s (some x) 0),
      under_ceiling N roof edge⟩
  | succ n ih =>
    let v := inserts N (n+1) x s
    let i := s.now.dots.length+n
    obtain ⟨chain,top,below⟩ := ih
    have size : v.now.dots.length = s.now.dots.length+(n+1) := (insert_size N (n+1) x s).1
    have tick : v.archive.length = s.archive.length+(n+1) := (insert_size N (n+1) x s).2
    have len : (rowLabels L s.archive.length n).length ≤ v.archive.length := by
      rw [rows_length le,tick]; exact Nat.le_refl _
    have m := birth_pass N v (some i) 0
    have old := chain.carry m (stamp_ext _ v.archive.length (.row (n+1)))
    rw [List.map_id] at old
    dsimp only
    rw [chain_snoc,rowLabels,trail,← tick,← size]
    exact ⟨.next (new_tag len N i (.row (n+1))) (over_base N chain.tag.bound) old,
      top.carry m,under_ceiling N top below⟩

theorem rowsDraw (le : L.length ≤ s.archive.length)
    (ok : draw N s x (n+1) = some u) (bank : BankAt L s x w y) :
    let M := rowLabels L s.archive.length n
    let i := s.now.dots.length+n
    M.length ≤ u.archive.length ∧ Chain M u n i (trail s.now.dots.length n) ∧
      u.now.below i w = true ∧ BankAt M u x w y := by
  have live := bank.carry (Passage.of_draw ok 0) (rows_extend L s.archive.length n)
  let p := paidBoard N s x
  let v := inserts N (n+1) x p
  have m := paid_pass N s x 0
  obtain ⟨chain,top,edge⟩ := buildRows N n (s := p) (L := L) (x := x) le
    (bank.roof.carry m) bank.lower
  have last := roof_pass N (n+1) v 0
  have result := chain.carry last (Extends.refl _)
  rw [List.map_id] at result
  refine ⟨?_,?_,?_,live⟩
  · rw [draw_result ok,rows_length le]
    apply Nat.le_trans _ (archive_le last)
    exact Nat.le_of_eq (insert_size N (n+1) x p).2.symm
  · rw [draw_result ok]
    exact result
  · rw [draw_result ok]
    exact last.below chain.tag.bound top.bound edge

end TimeTravelZF.Aux.Replay
