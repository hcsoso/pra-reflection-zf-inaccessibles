import TimeTravelZF.HistoryCodes

/-!
# Local recurrence for replay on arbitrary codes

An encoded pair always has two projections, even if it is not a valid
history. At a node we must first reject a malformed prefix. The last
move must also decode and run successfully. These checks characterize
the original list replay on all inputs.
-/

set_option autoImplicit false

namespace TimeTravelZF.Game
open Coding

private theorem node_fields {a b c d : Nat} (h : node a b = node c d) :
    a = c ∧ b = d := by
  have he : pair a b = pair c d := Nat.succ.inj h
  simpa using congrArg unpair he

theorem decode_node (x y : Nat) :
    decodeHistory (node x y) =
      (decodeHistory x).bind (fun h ↦ (Move.decode y).map (fun m ↦ h ++ [m])) := by
  apply Option.eq_of_eq_some
  intro h
  rw [decodeHistory_some, Option.bind_eq_some_iff]
  constructor
  · intro eq
    have rev : h = h.reverse.reverse := (List.reverse_reverse h).symm
    rw [rev] at eq ⊢
    revert eq
    cases h.reverse with
    | nil =>
      intro eq
      exact (Nat.succ_ne_zero _ eq.symm).elim
    | cons m t =>
      intro eq
      rw [List.reverse_cons, historyCode_snoc] at eq
      obtain ⟨hx, hy⟩ := node_fields eq
      rw [List.reverse_cons]
      exact ⟨_, decodeHistory_some.mpr hx, by rw [Move.decode_some.mpr hy]; rfl⟩
  · rintro ⟨u, hu, hm⟩
    obtain ⟨m, hd, he⟩ := Option.map_eq_some_iff.mp hm
    rw [← he, historyCode_snoc, decodeHistory_some.mp hu, Move.decode_some.mp hd]

theorem move_draw (x : Nat) :
    Move.decode (node 0 x) = some (.draw (unpair x).1 (unpair x).2) := by
  rw [Move.decode_some, Move.code, pair_unpair]

theorem move_trip (x : Nat) :
    Move.decode (node 1 x) =
      let q := (unpair x).2
      let r := (unpair q).2
      some (.trip (unpair x).1 (unpair q).1 (unpair r).1
        (unpair (unpair r).2).1 (unpair (unpair r).2).2) := by
  simp only [Move.decode_some, Move.code, pair_unpair]

theorem move_other (k x : Nat) : Move.decode (node (k + 2) x) = none := by
  cases h : Move.decode (node (k + 2) x) with
  | none => rfl
  | some m =>
    have eq := Move.decode_some.mp h
    cases m <;> rw [Move.code] at eq <;> have bad := (node_fields eq).1 <;> omega

def resultAt (N H : Nat) : Option State :=
  if N = 0 then none else (decodeHistory H).bind (run N (seed N))

def resume (N : Nat) (s : Option State) (m : Nat) : Option State :=
  s.bind (fun b ↦ (Move.decode m).bind (step N b))

theorem result_zero (N : Nat) :
    resultAt N 0 = if N = 0 then none else some (seed N) := by
  have h : decodeHistory 0 = some [] := decodeHistory_code []
  simp [resultAt, h, run]

theorem result_node (N x y : Nat) :
    resultAt N (node x y) = resume N (resultAt N x) y := by
  by_cases h : N = 0
  · simp [resultAt, h, resume]
  simp only [resultAt, h, ↓reduceIte, decode_node, resume]
  cases decodeHistory x with
  | none => rfl
  | some l =>
    cases Move.decode y with
    | none =>
      change none = (run N (seed N) l).bind (fun _ ↦ none)
      cases run N (seed N) l <;> rfl
    | some m =>
      simp only [Option.bind_some, Option.map_some, run_append, run]
      cases run N (seed N) l with
      | none => rfl
      | some s =>
        change (step N s m).bind some = step N s m
        cases step N s m <;> rfl

theorem result_iff (N H : Nat) : (resultAt N H).isSome = true ↔ legalCode N H = true := by
  cases N with
  | zero => cases h : decodeHistory H <;> simp [resultAt, legalCode, h]
  | succ n =>
    cases h : decodeHistory H <;> simp [resultAt, legalCode, h]

end TimeTravelZF.Game
