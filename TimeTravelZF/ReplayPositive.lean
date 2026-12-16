import TimeTravelZF.ReplayChoice

/-! A finite table of positive branch interfaces. A row names the
formula on which we branched and the remaining assumptions, in order.
The two special kinds of entry can be supplied independently. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

structure Signature where
  hole : F
  rest : List F
  height : Nat
  objDepth : Nat
  numDepth : Nat

def types (s : State) (w : Frame) (Γ : List F) :=
  Γ.map (onBoard s.now w.rep w.nums)

def FitsFrame (s : State) (w : Frame) (Γ : List F) :=
  (∀ i ∈ w.reps, i < s.now.dots.length) ∧
  ∀ A ∈ Γ, A.obj ≤ w.reps.length ∧ A.num ≤ w.nums.length

def fitsTest (s : State) (w : Frame) (Γ : List F) : Bool :=
  w.reps.all (fun i => decide (i < s.now.dots.length)) &&
  Γ.all (fun A => decide (A.obj ≤ w.reps.length ∧ A.num ≤ w.nums.length))

theorem fitsTest_iff (s : State) (w : Frame) (Γ : List F) :
    fitsTest s w Γ = true ↔ FitsFrame s w Γ := by
  simp [fitsTest,FitsFrame,List.all_eq_true]

def tableTest (table : List Signature) (special : EntryTest) : EntryTest :=
  fun s L w ctx =>
    if w.kind = .positive then
      match table[w.code]? with
      | none => false
      | some row =>
        decide (w.hole = row.hole ∧ w.data = [] ∧ w.reps.length = row.objDepth ∧
          w.nums.length = row.numDepth ∧ 5 + 4*row.height ≤ s.now.budget ∧ s.now.pointer = none ∧
          ctx = types s w row.rest) && fitsTest s w (w.hole :: row.rest)
    else special s L w ctx

variable {s u : State} {w : Frame} {Γ : List F} {A : F} {r N : Nat}
    {L : Ledger} {table : List Signature} {special : EntryTest}
    {xs : Slots} {moves : List Move} {row : Signature}

theorem FitsFrame.bound (h : FitsFrame s w Γ) (mem : A ∈ Γ) (i : Nat) (hi : i < A.obj) :
    w.rep i < s.now.dots.length := by
  have lt := Nat.lt_of_lt_of_le hi (h.2 A mem).1
  unfold Frame.rep
  rw [List.getD,List.getElem?_eq_getElem lt]
  exact h.1 _ (List.getElem_mem lt)

theorem FitsFrame.keep (h : FitsFrame s w Γ) (m : Passage s u id r) : FitsFrame u w Γ :=
  ⟨fun _ hi => m.toGraded.valid (h.1 _ hi),h.2⟩

theorem FitsFrame.image (h : FitsFrame s w (w.hole :: Γ)) (m : Passage s u id r)
    (sa : s.now.Saturated) (sb : u.now.Saturated) (eq : xs.map Prod.fst = types s w Γ) :
    (moveSlots u id xs).map Prod.fst = types u w Γ := by
  have aux : (moveSlots u id xs).map Prod.fst =
      (xs.map Prod.fst).map (Body.send (point u.now ∘ id)) := by
    simp only [moveSlots,List.map_map]; rfl
  rw [aux,eq,types,types,List.map_map]
  apply List.map_congr_left
  intro B mem
  exact send_onBoard m.toGraded sa sb B w.rep w.nums
    (h.bound (List.mem_cons_of_mem _ mem))

theorem table_positive (kind : w.kind = .positive) (atCode : table[w.code]? = some row) :
    tableTest table special s L w (xs.map Prod.fst) = true ↔
      (w.hole = row.hole ∧ w.data = [] ∧ w.reps.length = row.objDepth ∧
          w.nums.length = row.numDepth ∧ 5 + 4*row.height ≤ s.now.budget ∧ s.now.pointer = none ∧
        xs.map Prod.fst = types s w row.rest) ∧ FitsFrame s w (w.hole :: row.rest) := by
  simp only [tableTest,kind,ite_true,atCode,Bool.and_eq_true,decide_eq_true_eq,fitsTest_iff]

/-- A genuine successful choice from typed live assumptions. The budget
of the positive child is checked on its intermediate page. -/
theorem choose_positive {x : Nat}
    (ok : run N (seed N) moves = some s) (base : Regularity.Base s.now x)
    (kind : w.kind = .positive) (atCode : table[w.code]? = some row)
    (hole : w.hole = row.hole) (plain : w.data = [])
    (obj : w.reps.length = row.objDepth) (num : w.nums.length = row.numDepth)
    (clear : s.now.pointer = none) (budget : 6 + 4*row.height ≤ s.now.budget)
    (credits : sourceGrade w.hole + 1 ≤ N)
    (fit : FitsFrame s w (w.hole :: row.rest))
    (typed : xs.map Prod.fst = types s w row.rest)
    (old : Holds N (tableTest table special) L s xs) :
    ∃ u ys, choose N s x w xs = some (u,ys) ∧
      run N (seed N) (moves ++ [.draw x 2]) = some u ∧
      5 + 4*row.height ≤ u.now.budget ∧
      ys.map Prod.fst = types u w (w.hole.neg :: row.rest) ∧
      Holds N (tableTest table special) L u ys := by
  have room : 1 < s.now.budget := by omega
  have prepared : Prepared s w :=
    ⟨(fit.2 _ (List.mem_cons_self ..)).1,(fit.2 _ (List.mem_cons_self ..)).2,
      fit.bound (List.mem_cons_self ..)⟩
  have sat : (page N s x).now.Saturated := by
    simp only [page,Minimum.roofs_succ,Board.Saturated,State.birth,List.length_append,
      List.length_cons,List.length_nil]
    exact ⟨_,_,rfl⟩
  have pass := page_pass N s x 0
  have gate : tableTest table special (page N s x) L w
      ((moveSlots (page N s x) id xs).map Prod.fst) = true :=
    (table_positive kind atCode).mpr ⟨⟨hole,plain,obj,num,by rw [(page_controls room N x).1]; omega,
      (page_controls room N x).2.trans clear,fit.image pass (saturated_run ok) sat typed⟩,fit.keep pass⟩
  obtain ⟨u,out,play,ct,_,good⟩ := choose_correct ok base room credits prepared old gate
  have drawOk : draw N s x 2 = some u := by
    rw [run_append,ok] at play
    change ((draw N s x 2).bind fun t => some t) = some u at play
    cases e : draw N s x 2 <;> rw [e] at play <;> exact play
  refine ⟨u,_,out,play,by omega,?_,good⟩
  rw [List.map_cons,fit.image (Passage.of_draw drawOk 0) (saturated_run ok)
    (saturated_run play) typed]
  rfl

/-- When a positive entry resumes, the full context is checked on the
output board at its prescribed budget, with the missing assumption first. -/
theorem resume_positive {c : Resumption}
    (d : Delivered N (tableTest table special) L moves c)
    (kind : c.frame.kind = .positive) :
    ∃ row, table[c.frame.code]? = some row ∧
      c.frame.reps.length = row.objDepth ∧ c.frame.nums.length = row.numDepth ∧
      5 + 4*row.height ≤ c.out.now.budget ∧ c.out.now.pointer = none ∧
      FitsFrame c.out c.frame (row.hole :: row.rest) ∧
      c.inputs.map Prod.fst = types c.out c.frame (row.hole :: row.rest) ∧
      Holds N (tableTest table special) L c.out c.inputs := by
  obtain ⟨b,K,deps,v,_,gate,ct,pin,maps,inputs⟩ := d.origin
  cases atCode : table[c.frame.code]? with
  | none => simp [tableTest,kind,atCode] at gate
  | some row =>
    obtain ⟨⟨hole,_,obj,num,budget,clear,typed⟩,fit⟩ := (table_positive kind atCode).mp gate
    refine ⟨row,rfl,obj,num,by rw [ct]; exact budget,pin.trans clear,?_,?_,d.inputs⟩
    · rw [← hole]
      exact fit.keep (maps 0)
    · rw [inputs,List.map_cons,fit.image (maps 0) (frozenSat b) (saturated_run d.legal) typed,
        ← hole]
      rfl

end TimeTravelZF.Aux.Replay
