import TimeTravelZF.InaccessibleCommit
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}

def batch (l : List Birth) := listCode Birth.code l.reverse

def decodeBatch (h : Nat) : Option (List Birth) :=
  (Move.decode (node 0 h)).bind fun a =>
    match a with
    | .draw l => some l
    | _ => none

theorem fields {i j k l : Nat} (eq : node i j = node k l) : i = k ∧ j = l := by
  have h : pair i j = pair k l := Nat.succ.inj eq
  simpa only [unpair_pair,Prod.mk.injEq] using congrArg unpair h

theorem batch_iff {l : List Birth} {h : Nat} : decodeBatch h = some l ↔ batch l = h := by
  constructor
  · intro e
    obtain ⟨a,ha,eq⟩ := Option.bind_eq_some_iff.mp e
    cases a with
    | draw r => cases eq; exact (fields (Move.decode_iff.mp ha)).2
    | descend | travel => contradiction
  · rintro rfl
    have ok : Move.decode (node 0 (batch l)) = some (.draw l) := Move.decode_iff.mpr rfl
    rw [decodeBatch,ok]
    rfl

theorem batch_zero : decodeBatch 0 = some [] := batch_iff.mpr rfl

theorem batch_snoc (l : List Birth) (a : Birth) :
    batch (l ++ [a]) = node a.code (batch l) := by simp [batch]

theorem batch_node (i j : Nat) :
    decodeBatch (node i j) = (decodeBatch j).bind fun l =>
      (decodeBirth i).map (fun a => l ++ [a]) := by
  apply Option.eq_of_eq_some
  intro l
  rw [batch_iff,Option.bind_eq_some_iff]
  constructor
  · intro eq
    have rev : l = l.reverse.reverse := (List.reverse_reverse l).symm
    rw [rev] at eq ⊢
    revert eq
    cases l.reverse with
    | nil => exact fun h => False.elim (Nat.succ_ne_zero _ h.symm)
    | cons a r =>
      rw [List.reverse_cons,batch_snoc]
      intro he
      obtain ⟨x,y⟩ := fields he
      exact ⟨_,batch_iff.mpr y,by rw [birth_iff.mpr x]; rfl⟩
  · rintro ⟨r,hr,hm⟩
    obtain ⟨a,hd,rfl⟩ := Option.map_eq_some_iff.mp hm
    rw [batch_snoc,batch_iff.mp hr,birth_iff.mp hd]

def segment (n N : Nat) (s : State) (h : Nat) : Option (Bool × State) := do
  let l ← decodeBatch h
  let u ← births n N s false l
  return (!l.isEmpty,u)

def more (n N : Nat) (i : Nat) (r : Option (Bool × State)) : Option (Bool × State) := do
  let (c,s) ← r
  let a ← decodeBirth i
  let t ← birth n N s c a
  return (true,t)

theorem segment_zero (n N : Nat) (s : State) : segment n N s 0 = some (false,s) := by
  simp [segment,batch_zero,births]

theorem births_last (n N : Nat) (s : State) (c : Bool) (l : List Birth) (a : Birth) :
    births n N s c (l ++ [a]) =
      (births n N s c l).bind (fun u => birth n N u (c || !l.isEmpty) a) := by
  induction l generalizing s c with
  | nil =>
    simp only [List.nil_append,births,Option.bind_some]
    cases c <;> simp
  | cons x l ih =>
    simp only [List.cons_append,births]
    cases birth n N s c x with
    | none => rfl
    | some u => cases c <;> exact ih u true

theorem segment_node (n N : Nat) (s : State) (i j : Nat) :
    segment n N s (node i j) = more n N i (segment n N s j) := by
  simp only [segment,batch_node,more,bind,pure]
  cases decodeBatch j with
  | none => rfl
  | some l =>
    simp only [Option.bind_some]
    cases e : births n N s false l with
    | none =>
      cases decodeBirth i with
      | none => rfl
      | some a => simp [births_last,e]
    | some u =>
      cases decodeBirth i with
      | none => rfl
      | some a =>
        simp only [Option.map_some,Option.bind_some,births_last,e,Bool.false_or]
        have ne : (l ++ [a]).isEmpty = false := by cases l <;> rfl
        rw [ne]
        cases birth n N u (!l.isEmpty) a <;> rfl

end Machine
end TimeTravelZF.Inaccessible
