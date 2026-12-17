import TimeTravelZF.ZeroHistory
import TimeTravelZF.Prefixes
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Zero
open Game (companion companion_iff)
variable {N i j x z : Nat} {a b : List Game.Dot} {g f : Dots.Edges}
variable {k m d : Game.Dot}
variable {p q : Game.Board} {s : Game.State} {t : State}

open Prefixes

def schedule (N : Nat) (a : Nat → Game.Move) (i : Nat) : Move :=
  ((translate N (first a (i+1)))[i]?).getD initial

theorem agreement (N : Nat) (a : Nat → Game.Move) (i : Nat) :
    first (schedule N a) i = (translate N (first a i)).take i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have bound (j : Nat) : j < (translate N (first a j)).length := by
      have lo := (encode_size N (Game.seed N) (first a j)).1
      rw [show (first a j).length = j by simp [first]] at lo
      rw [translate,List.length_cons]
      omega
    have ext : ∃ w, translate N (first a (i+1)) = translate N (first a i) ++ w := by
      obtain ⟨w,eq⟩ := encode_append N (Game.seed N) (first a i) [a i]
      have next : first a (i+1) = first a i ++ [a i] := by simp [first,List.range_succ]
      exact ⟨w,by rw [next,translate,eq,translate,List.cons_append]⟩
    obtain ⟨w,eq⟩ := ext
    have old : (translate N (first a (i+1))).take i = (translate N (first a i)).take i := by
      rw [eq,List.take_append_of_le_length (Nat.le_of_lt (bound i))]
    have lt : i < (translate N (first a (i+1))).length := Nat.lt_trans (Nat.lt_succ_self i) (bound _)
    have chosen : schedule N a i = (translate N (first a (i+1)))[i] := by
      rw [schedule,List.getElem?_eq_getElem lt]
      rfl
    rw [List.take_succ_eq_append_getElem lt,old,← ih,← chosen]
    simp [first,List.range_succ]

theorem prefixOK {a : Nat → Game.Move} (ok : Game.Legal N (first a i)) :
    legal 0 (N+1) (first (schedule N a) i) = true := by
  rw [agreement]
  apply closed (l := (translate N (first a i)).drop i)
  rw [List.take_append_drop]
  exact simulation ok

theorem stopTransfer {a : Nat → Game.Move}
    (h : StopAt (fun l => legal 0 (N+1) l = true) (schedule N a)) :
    StopAt (Game.Legal N) a := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,fun ok => hj (prefixOK ok)⟩

end TimeTravelZF.Inaccessible.Zero
