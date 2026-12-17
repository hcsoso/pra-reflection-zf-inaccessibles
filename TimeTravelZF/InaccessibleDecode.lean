import TimeTravelZF.ZeroCode
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping

private def verify {α : Type} (enc : α → Nat) (raw : Nat → Option α) (n : Nat) := do
  let x ← raw n
  guard (enc x = n)
  return x

private theorem verify_iff {α : Type} {enc : α → Nat} {raw : Nat → Option α}
    (ok : ∀ x, raw (enc x) = some x) {n : Nat} {x : α} :
    verify enc raw n = some x ↔ enc x = n := by
  constructor
  · intro h
    simp only [verify,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
    obtain ⟨y,_,_,test,rfl⟩ := h
    exact Zero.checked test
  · rintro rfl
    simp [verify,ok,guard]

private def readBirth (n : Nat) : Birth :=
  let p := unpair (n-1)
  if p.1 = 0 then .roof p.2 else .insert p.2

private theorem readBirth_code (d : Birth) : readBirth d.code = d := by
  cases d <;> simp [readBirth,Birth.code,node]

private def readList {α : Type} (read : Nat → α) : Nat → Nat → List α
  | 0,_ => []
  | _+1,0 => []
  | f+1,p+1 => read (unpair p).1 :: readList read f (unpair p).2

private theorem readList_code {α : Type} {read : Nat → α} {enc : α → Nat}
    (ok : ∀ x, read (enc x) = x) (l : List α) {fuel : Nat} (le : listCode enc l ≤ fuel) :
    readList read fuel (listCode enc l) = l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x l ih =>
    have lt := Nat.lt_of_lt_of_le (right_lt_node (enc x) (listCode enc l)) le
    cases fuel with
    | zero => omega
    | succ f => simp [node,readList,ok,ih (Nat.le_of_lt_succ lt)]

private def rawMove (n : Nat) : Move :=
  let p := unpair (n-1)
  let a := unpair p.2
  let b := unpair a.2
  let c := unpair b.2
  match p.1 with
  | 0 => .draw (readList readBirth p.2 p.2).reverse
  | 1 => .descend p.2
  | _ => .travel a.1 b.1 c.1 c.2

private theorem rawMove_code (m : Move) : rawMove m.code = m := by
  cases m with
  | draw l =>
    have h := readList_code readBirth_code l.reverse (Nat.le_refl _)
    simp [rawMove,Move.code,node,h]
  | descend | travel => simp [rawMove,Move.code,node]

def Move.decode := verify Move.code (fun n => some (rawMove n))

theorem Move.decode_iff {m : Move} {n : Nat} : Move.decode n = some m ↔ m.code = n :=
  verify_iff (enc := Move.code) (raw := fun i => some (rawMove i))
    (fun x => congrArg some (rawMove_code x))

def decode := verify tape (fun n => some (readList rawMove n n).reverse)

theorem decode_iff {l : List Move} {n : Nat} : decode n = some l ↔ tape l = n := by
  apply verify_iff
  intro xs
  simp only [tape,readList_code rawMove_code xs.reverse (Nat.le_refl _),List.reverse_reverse]

def legalCode (n N h : Nat) := (decode h).any (legal n N)

theorem legalCode_iff {n N h : Nat} :
    legalCode n N h = true ↔ ∃ l, tape l = h ∧ legal n N l = true := by
  unfold legalCode
  constructor
  · cases e : decode h with
    | none => simp
    | some l => exact fun ok => ⟨l,decode_iff.mp e,ok⟩
  · rintro ⟨l,eq,ok⟩
    rw [decode_iff.mpr eq]
    exact ok

end TimeTravelZF.Inaccessible
