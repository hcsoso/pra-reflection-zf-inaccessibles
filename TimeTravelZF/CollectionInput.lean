import TimeTravelZF.RightCall

/-! In the challenged collection instance, the witness need not lie
below Q. The matrix ignores the slot for Q. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Trigger
open Game

def pairEnv (x y : Nat) (ρ : Nat → Nat) := ZF.push x (ZF.push y ρ)
def target (C : ZF.Formula) := F.ex (.conj (.mem 0 2) (Relation.atPair C 1 0 3))

theorem pair_eq (s : State) (x y q : Nat) (ρ : Nat → Nat) (C : ZF.Formula) :
    onBoard s.now (ZF.push y (pairEnv x q ρ)) [] (Relation.atPair C 1 0 3) =
      onBoard s.now (pairEnv x y ρ) [] (F.embed C) := by
  unfold Relation.atPair onBoard actual
  rw [← F.embed_rename,close_rename]
  congr 1
  funext j
  match j with | 0 | 1 | _+2 => rfl

theorem target_grade (C : ZF.Formula) :
    sourceGrade (target C) = sourceGrade (F.embed C) := by
  simp [target,Relation.atPair,← F.embed_rename,sourceGrade,grade_rename]

theorem target_width {C : ZF.Formula} {n : Nat} (sc : C.Scoped (n+2)) :
    (target C).obj ≤ n+2 := by
  have ok : (C.rename (Relation.args 1 0 3)).Scoped (n+3) := by
    apply ZF.Formula.scoped_rename sc
    intro k hk
    match k with
    | 0 => change 1 < _; omega
    | 1 => exact Nat.succ_pos _
    | k+2 => change k+3 < _; omega
  have h := (F.embed_fits ok 0).1
  simp only [target,Relation.atPair,F.obj]
  omega

variable {N q a x y : Nat} {s : State} {L : Ledger} {C : ZF.Formula}
    {params : List Nat} {check : EntryTest} {e m arg : Evidence} {ρ : Nat → Nat}

theorem collection_input (h : Valid N check L s
    (onBoard s.now (ZF.push q (coords params)) [] (hole C (.collectAt a))) e) :
    ∃ x y m arg no, e = .witness x (.pair m (.pair (.witness y arg) no)) ∧
      x < s.now.dots.length ∧ y < s.now.dots.length ∧
      Valid N check L s (.mem (pt s x) (pt s (coords params a))) m ∧
      Valid N check L s (onBoard s.now (pairEnv x y (coords params)) [] (F.embed C)) arg ∧
      Valid N check L s (.neg (onBoard s.now (pairEnv x q (coords params)) [] (target C))) no := by
  simp only [hole] at h
  obtain ⟨x,d,rfl,hx,val⟩ := takeWitness h
  obtain ⟨m,b,rfl,mem,tail⟩ := takePair val
  obtain ⟨r,no,rfl,wit,denied⟩ := takePair tail
  obtain ⟨y,arg,rfl,hy,yes⟩ := takeWitness (D := Relation.atPair C 1 0 3)
    (ρ := pairEnv x q (coords params)) wit
  rw [pair_eq] at yes
  exact ⟨x,y,m,arg,no,rfl,hx,hy,mem,yes,denied⟩

theorem hit_value (hy : y < s.now.dots.length)
    (mem : Valid N check L s (.mem (pt s y) (pt s q)) m)
    (yes : Valid N check L s (onBoard s.now (pairEnv x y ρ) [] (F.embed C)) arg) :
    Valid N check L s (onBoard s.now (pairEnv x q ρ) [] (target C))
      (.witness y (.pair m arg)) := by
  apply Valid.ex hy
  rw [actual_ex (key s.now.dots.length s.now.graph.same ∘ pairEnv x q ρ) [] _ rfl]
  have eq : ZF.push (point s.now y) (point s.now ∘ pairEnv x q ρ) =
      point s.now ∘ ZF.push y (pairEnv x q ρ) := by
    funext j
    cases j <;> rfl
  erw [eq]
  rw [← pair_eq s x y q] at yes
  exact .conj mem yes

end TimeTravelZF.Aux.Replay.Trigger
