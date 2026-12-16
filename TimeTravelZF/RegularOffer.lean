import TimeTravelZF.RegularGate

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Reg
open Game

variable {P : List Site} {N x a base : Nat} {s u : State} {L : Ledger}
  {next test : EntryTest} {d m e : Evidence} {moves : List Move} {z : Config}

theorem Candidate.offer (h : Candidate N test L s a x d m)
    (neg : Valid N test L s (.neg (overlap (pt s a) (pt s x))) e) :
    Valid N test L s (goal (pt s a)) (.witness x (.pair m e)) := by
  apply Valid.ex h.member
  exact .conj h.value neg

def propose (N : Nat) (s : State) (base a x : Nat) (d m : Evidence) : Option Resumption := do
  let u ← draw N s base 2
  let e := denial N s base (frame a x) (stash s a x d m)
  call N u (d.send id) (.witness x (.pair (m.send id) e))

theorem Candidate.propose_correct (h : Candidate N (check P N next) L s a x d m)
    (ok : run N (seed N) moves = some s) (large : 1 < N) (budget : s.now.budget = N)
    (pin : s.now.pointer = some x) (eligible : Regularity.Base s.now base) :
    ∃ c, propose N s base a x d m = some c ∧
      Delivered N (check P N next) L (moves ++ [.draw base 2]) c := by
  have ready : Prepared s (frame a x) := by
    refine ⟨Nat.le_refl 2,Nat.le_refl 0,?_⟩
    intro i hi
    change i < 2 at hi
    match i with
    | 0 => exact h.domain
    | 1 => exact h.member
    | _+2 => omega
  have paid : sourceGrade (frame a x).hole + 1 ≤ N := by change 1 ≤ N; omega
  obtain ⟨u,_,play,_,_,values⟩ := choose_correct ok eligible (by omega) paid ready h.save
    (h.accept ok large budget pin base)
  have drawn : draw N s base 2 = some u := readStep ok play
  have carried := h.carry (Passage.of_draw drawn) (saturated_run ok) (saturated_run play)
  have neg := values _ (List.mem_cons_self ..)
  have yes := carried.offer neg
  obtain ⟨c,exec,done⟩ := call_correct play carried.deny yes
  exact ⟨c,by simp only [propose,drawn,bind,Option.bind,exec],done⟩

def padding (N : Nat) (z : Config) (x : Nat) :=
  List.replicate (z.board.now.budget-1) (Move.draw (retained N (seed N) z.history 0) 1) ++
    [.draw x 1]

def attempt (P : List Site) (N : Nat) (z : Config) (a x : Nat) (d m : Evidence) :
    Option Config := do
  let base := retained N (seed N) z.history 0
  let u ← run N z.board (padding N z x)
  let c ← propose N u base a x (d.send id) (m.send id)
  resumeBlock P z (padding N z x ++ [.draw base 2]) c

theorem attempt_correct (prg : ProgramOK P N)
    (ok : StateOK P (Trigger.gate N (gate N next)) N z)
    (h : Candidate N (check P N next) z.labels z.board a x d m)
    (pos : 0 < z.board.now.budget) (allowed : Regularity.Allowed z.board.now x) :
    ExtStep P (Trigger.gate N (gate N next)) N z (attempt P N z a x d m) := by
  have sat := saturated_run ok.play
  have large : 1 < N := h.deny.denialGrade (caps_run ok.play).1
  have edge := Trigger.pathAt sat h.member h.domain (h.value.edge sat)
  obtain ⟨u,_,play,budget,pin,base,_,_,_,keep,_,_⟩ :=
    Regularity.pin_candidate ok.play large pos edge allowed
  have portion : run N z.board (padding N z x) = some u := by
    rw [run_append,ok.play] at play
    exact play
  have pass (r : Nat) : Passage z.board u id r :=
    ⟨Graded.of_preserves keep r,(retain_run portion).page⟩
  have carried := h.carry pass sat (saturated_run play)
  obtain ⟨c,exec,done⟩ := carried.propose_correct play large budget pin base
  rw [List.append_assoc] at done
  simp only [attempt,portion,exec,bind,Option.bind]
  exact resumeBlock_correct prg ok done

end TimeTravelZF.Aux.Replay.Reg
