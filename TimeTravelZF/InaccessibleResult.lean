import TimeTravelZF.InaccessibleDecode
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping

variable {n N i j : Nat}

theorem tape_snoc (l : List Move) (m : Move) : tape (l ++ [m]) = node m.code (tape l) := by
  simp [tape]

theorem decode_node (i j : Nat) :
    decode (node i j) =
      (decode j).bind fun l => (Move.decode i).map (fun m => l ++ [m]) := by
  apply Option.eq_of_eq_some
  intro l
  rw [decode_iff,Option.bind_eq_some_iff]
  constructor
  · intro eq
    have rev : l = l.reverse.reverse := (List.reverse_reverse l).symm
    rw [rev] at eq ⊢
    revert eq
    cases l.reverse with
    | nil => exact fun h => False.elim (Nat.succ_ne_zero _ h.symm)
    | cons m r =>
      rw [List.reverse_cons,tape_snoc]
      intro he
      have pairEq : pair m.code (tape r.reverse) = pair i j := Nat.succ.inj he
      have fields := congrArg unpair pairEq
      simp only [unpair_pair,Prod.mk.injEq] at fields
      exact ⟨_,decode_iff.mpr fields.2,by rw [Move.decode_iff.mpr fields.1]; rfl⟩
  · rintro ⟨r,hr,hm⟩
    obtain ⟨m,hd,rfl⟩ := Option.map_eq_some_iff.mp hm
    rw [tape_snoc,decode_iff.mp hr,Move.decode_iff.mp hd]

def result (n N h : Nat) : Option State :=
  if N = 0 then none else (decode h).bind (run n N (seed n N))

def resume (n N : Nat) (s : Option State) (i : Nat) :=
  s.bind (fun b => (Move.decode i).bind (step n N b))

theorem result_zero (n N : Nat) :
    result n N 0 = if N = 0 then none else some (seed n N) := by
  have h : decode 0 = some [] := decode_iff.mpr rfl
  simp [result,h,run]

theorem result_node (n N i j : Nat) :
    result n N (node i j) = resume n N (result n N j) i := by
  by_cases e : N = 0
  · simp [result,e,resume]
  simp only [result,e,↓reduceIte,decode_node,resume]
  cases decode j with
  | none => rfl
  | some l =>
    cases Move.decode i with
    | none =>
      change none = (run n N (seed n N) l).bind (fun _ => none)
      cases run n N (seed n N) l <;> rfl
    | some a =>
      simp only [Option.bind_some,Option.map_some,run_append,run]
      cases run n N (seed n N) l with
      | none => rfl
      | some s =>
        change (step n N s a).bind some = step n N s a
        cases step n N s a <;> rfl

theorem result_iff (n N h : Nat) :
    (result n N h).isSome = true ↔ legalCode n N h = true := by
  cases N <;> cases e : decode h <;> simp [result,legalCode,legal,e]

end TimeTravelZF.Inaccessible
