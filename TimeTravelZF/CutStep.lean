import TimeTravelZF.CutSites

/-! A checked cut steps to its negative premise. Its positive premise
can be entered later through the program counter saved in the denial.
The new counter is determined by the lengths of the intervening tables. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

def entry (P : List Site) := tableTest (P.map Site.signature)

structure Active (P : List Site) (special : EntryTest) (N : Nat) (L : Ledger)
    (s : State) (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) (pc : Nat) : Prop where
  checked : t.check w.reps.length w.nums.length Γ = true
  placed : ∃ a b : List Site, a.length = pc ∧
    P = a ++ (sites t w.reps.length w.nums.length Γ ++ b)
  room : 5 + 4*height t ≤ s.now.budget
  clear : s.now.pointer = none
  fit : FitsFrame s w Γ
  typed : xs.map Prod.fst = types s w Γ
  valid : Holds N (entry P special) L s xs

variable {N pc : Nat} {L : Ledger} {s : State} {moves : List Move}
    {P : List Site} {special : EntryTest} {A : F} {l r : Tree} {Γ : Ctx}
    {w : Frame} {xs : Slots}

def branch (w : Frame) (pc : Nat) (A : F) : Frame :=
  ⟨.positive,pc,[],A,w.reps,w.nums⟩

def rightPC (pc : Nat) (w : Frame) (A : F) (Γ : Ctx) (l : Tree) :=
  pc + 1 + (sites l w.reps.length w.nums.length (A :: Γ)).length

theorem cutStep (ok : run N (seed N) moves = some s)
    (limit : budgetFor P ≤ N)
    (h : Active P special N L s (.cut A l r) Γ w xs pc) :
    let x := retained N (seed N) moves 0
    ∃ u ys, choose N s x (branch w pc A) xs = some (u,ys) ∧
      run N (seed N) (moves ++ [.draw x 2]) = some u ∧
      Active P special N L u r (A.neg :: Γ) w ys (rightPC pc w A Γ l) := by
  let x := retained N (seed N) moves 0
  let p : Site := ⟨w.reps.length,w.nums.length,A,Γ,l⟩
  obtain ⟨a,b,len,placed⟩ := h.placed
  rw [sites] at placed
  have atPC : P[pc]? = some p := by
    rw [placed,← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have sig : (P.map Site.signature)[pc]? = some p.signature := by
    rw [List.getElem?_map,atPC]; rfl
  have valid := h.checked
  simp only [Tree.check,Bool.and_eq_true] at valid
  have scope := of_decide_eq_true valid.1.1
  have fit : FitsFrame s (branch w pc A) (A :: Γ) := by
    refine ⟨h.fit.1,?_⟩
    intro B hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact scope
    · exact h.fit.2 B hb
  have room := h.room
  rw [height] at room
  have credits : sourceGrade A + 1 ≤ N :=
    Nat.le_trans (budgetFor_mem (List.mem_of_getElem? atPC)) limit
  obtain ⟨u,ys,ch,play,_,typed,good⟩ :=
    choose_positive (w := branch w pc A) (special := special) ok (Regularity.seed_base ok)
      rfl sig rfl rfl rfl rfl h.clear (by change 6 + 4*height l ≤ _; omega) credits fit h.typed h.valid
  have drawn : draw N s x 2 = some u := by
    rw [run_append,ok] at play
    change ((draw N s x 2).bind fun t => some t) = some u at play
    cases e : draw N s x 2 <;> rw [e] at play <;> exact play
  obtain ⟨_,other,count,pin⟩ := Regularity.ordinary (Regularity.seed_base ok) (by omega) N 2 (by decide)
  rw [Option.some.inj (other.symm.trans drawn)] at count pin
  refine ⟨u,ys,ch,play,valid.2,?_,by omega,pin.trans h.clear,?_,typed,good⟩
  · refine ⟨a ++ (p :: p.sub),b,?_,?_⟩
    · simp only [List.length_append,List.length_cons,len,rightPC]
      change pc + ((sites l w.reps.length w.nums.length (A :: Γ)).length+1) = _
      omega
    · rw [placed]
      simp only [List.append_assoc,List.cons_append]
      rfl
  · have next := fit.keep (Passage.of_draw drawn 0)
    refine ⟨next.1,?_⟩
    intro B hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact scope
    · exact h.fit.2 B hb

/-- A returned code selects a checked subtree, with its own remaining
table exactly where the next nested cut will look for it. -/
theorem resumeSite {c : Resumption} (order : Ordered P)
    (h : Delivered N (entry P special) L moves c) (kind : c.frame.kind = .positive) :
    ∃ p, P[c.frame.code]? = some p ∧
      Active P special N L c.out p.child (p.hole :: p.ctx) c.frame c.inputs
        (c.frame.code+1) := by
  obtain ⟨row,code,obj,num,room,clear,fit,typed,good⟩ := resume_positive h kind
  rw [List.getElem?_map] at code
  obtain ⟨p,atPC,rfl⟩ := Option.map_eq_some_iff.mp code
  obtain ⟨checked,a,b,len,place⟩ := order _ _ atPC
  change c.frame.reps.length = p.n at obj
  change c.frame.nums.length = p.m at num
  refine ⟨p,atPC,?_,?_,room,clear,fit,typed,good⟩
  · rw [obj,num]; exact checked
  · refine ⟨a ++ [p],b,by simp [len],?_⟩
    rw [obj,num,place,List.append_assoc]
    rfl

end TimeTravelZF.Aux.Replay
