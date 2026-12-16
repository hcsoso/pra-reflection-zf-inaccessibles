import TimeTravelZF.RegularCall
import TimeTravelZF.MixedInduction

/-! Instead of reconstructing old evidence from the live board, save
the already constructed denials with the original denial of minimum. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Least
open Game

def smaller (A : F) := F.exN (.conj (.lt (.var 0) (.var 1)) (A.substN (under nextVar)))

def decode : F → F
  | .exN (.conj _ B) => B.instN (.var 0)
  | A => A

theorem decode_smaller (A : F) : decode (smaller A) = A := cancelN A

def frame (w : Frame) (A : F) (j : Nat) : Frame :=
  ⟨.minimum,0,[],smaller A,w.reps,j :: w.nums⟩

def goal (s : State) (w : Frame) (A : F) := onBoard s.now w.rep w.nums (leastNumber A)
def question (s : State) (w : Frame) (A : F) (j : Nat) :=
  onBoard s.now w.rep (j :: w.nums) (smaller A)
def instanceAt (s : State) (w : Frame) (A : F) (j : Nat) :=
  onBoard s.now w.rep (j :: w.nums) A

def expected (s : State) (w : Frame) (A : F) (j : Nat) :=
  (goal s w A).neg :: (List.range j).map fun i => (question s w A i).neg

def gate : EntryTest := fun s _ f ctx =>
  match f.nums with
  | [] => false
  | j :: ns =>
    let w := {f with nums := ns}
    let A := decode f.hole
    decide (f.hole = smaller A ∧ A.Fits w.reps.length (ns.length+1) ∧
      ctx = expected s w A j) && f.reps.all (fun i => decide (i < s.now.dots.length))

def tests (N : Nat) := Trigger.gate N (Reg.gate N gate)
abbrev check (P : List Site) (N : Nat) := entry P (tests N)

variable {P : List Site} {N j i : Nat} {s u : State} {w : Frame} {L : Ledger}
    {A : F} {xs : Slots} {e d : Evidence}

structure Fits (s : State) (w : Frame) (A : F) : Prop where
  scopeOK : A.Fits w.reps.length (w.nums.length+1)
  live : ∀ i ∈ w.reps, i < s.now.dots.length

theorem Fits.bound (h : Fits s w A) (i : Nat) (hi : i < A.obj) :
    w.rep i < s.now.dots.length := by
  have lt := Nat.lt_of_lt_of_le hi h.scopeOK.1
  rw [Frame.rep,List.getD,List.getElem?_eq_getElem lt]
  exact h.live _ (List.getElem_mem lt)

theorem Fits.keep {r : Nat} (h : Fits s w A) (m : Passage s u id r) : Fits u w A :=
  ⟨h.scopeOK,fun i hi => m.toGraded.valid (h.live i hi)⟩

theorem dimensions (A : F) :
    (smaller A).obj = A.obj ∧ (smaller A).num ≤ A.num+1 ∧
    (leastNumber A).obj = A.obj := by
  have b := numShift A (under nextVar) (by
    intro i
    cases i with
    | zero => exact Nat.le_succ _
    | succ => exact Nat.le_refl _)
  simp only [leastNumber,smaller,F.obj,F.num,width]
  omega

theorem grades (A : F) :
    sourceGrade (smaller A) = sourceGrade A ∧ sourceGrade (leastNumber A) = sourceGrade A+1 := by
  simp only [leastNumber,smaller,sourceGrade,grade_substN]
  omega

theorem Fits.accept (h : Fits s w A) (typed : xs.map Prod.fst = expected s w A j) :
    check P N s L (frame w A j) (xs.map Prod.fst) = true := by
  simp only [check,entry,tableTest,tests,Trigger.gate,Reg.gate,gate,frame,reduceCtorEq,
    ite_false,decode_smaller,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨True.intro,h.scopeOK,typed⟩,h.live⟩

theorem Fits.image {r : Nat} (h : Fits s w A) (m : Passage s u id r)
    (sa : s.now.Saturated) (sb : u.now.Saturated) (typed : xs.map Prod.fst = expected s w A j) :
    (moveSlots u id xs).map Prod.fst = expected u w A j := by
  have eq : (moveSlots u id xs).map Prod.fst =
      (xs.map Prod.fst).map (Body.send (point u.now ∘ id)) := by
    simp only [moveSlots,List.map_map]; rfl
  rw [eq,typed,expected,expected,List.map_cons,List.map_map]
  congr 1
  · unfold goal
    rw [Body.send,send_onBoard m.toGraded sa sb _ _ _ (by rw [(dimensions A).2.2]; exact h.bound)]
    rfl
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,question,Body.send]
    rw [send_onBoard m.toGraded sa sb _ _ _ (by rw [(dimensions A).1]; exact h.bound)]
    rfl

theorem offer (value : Valid N (check P N) L s (instanceAt s w A j) e)
    (neg : Valid N (check P N) L s (question s w A j).neg d) :
    Valid N (check P N) L s (goal s w A) (.number j (.pair e d)) := by
  unfold goal leastNumber
  exact number_iff.mpr ⟨j,_,rfl,.conj value neg⟩

theorem challenge (h : Valid N (check P N) L s (question s w A j) e) :
    ∃ i p, e = .number i (.pair .atom p) ∧ i < j ∧
      Valid N (check P N) L s (instanceAt s w A i) p := by
  unfold question smaller at h
  obtain ⟨i,d,rfl,val⟩ := (number_iff (w := w.numCons j)).mp h
  obtain ⟨l,p,rfl,lt,yes⟩ := Trigger.takePair val
  have order : Valid N (check P N) L s (.lt (.val i) (.val j)) l := lt
  cases order with
  | lt bound =>
    refine ⟨i,p,rfl,bound,?_⟩
    change Valid N (check P N) L s (onBoard s.now w.rep (i :: j :: w.nums)
      (A.substN (under nextVar))) p at yes
    unfold onBoard actual at yes
    rw [close_sub] at yes
    have eq : Expr.read (Expr.values (i :: j :: w.nums)) ∘ under nextVar =
        Expr.values (i :: w.nums) := by
      funext k
      cases k <;> rfl
    rw [eq] at yes
    exact yes

end TimeTravelZF.Aux.Replay.Least
