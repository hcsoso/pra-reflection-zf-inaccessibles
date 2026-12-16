import TimeTravelZF.LowerLogic

/-! The terminal certificates produced by lowering are executed as a
single call. The positive evidence comes from the saved context, with
the actual witness reconstructed from the caller's environment. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game

def pairCall (N : Nat) (s : State) (Γ : Ctx) (A B : F) (xs : Slots) : Option Resumption := do
  let a ← xs[slot A Γ]?
  let b ← xs[slot B Γ]?
  let d ← xs[slot (A.conj B).neg Γ]?
  call N s d.2 (.pair a.2 b.2)

def objCall (N : Nat) (s : State) (Γ : Ctx) (A : F) (i : Nat) (w : Frame)
    (xs : Slots) : Option Resumption := do
  let a ← xs[slot (A.inst i) Γ]?
  let d ← xs[slot A.ex.neg Γ]?
  call N s d.2 (.witness (w.rep i) a.2)

def numCall (N : Nat) (s : State) (Γ : Ctx) (A : F) (t : Num) (w : Frame)
    (xs : Slots) : Option Resumption := do
  let a ← xs[slot (A.instN t) Γ]?
  let d ← xs[slot A.exN.neg Γ]?
  call N s d.2 (.number (t.eval w.nums) a.2)

variable {N pc i : Nat} {L : Ledger} {s : State} {moves : List Move}
    {P : List Site} {special : EntryTest} {A B : F} {l r : Tree} {Γ : Ctx}
    {w : Frame} {xs : Slots} {t : Num}

theorem pairStep (ok : run N (seed N) moves = some s)
    (h : Active P special N L s (.split A B l r) Γ w xs pc)
    (shape : Normal (.split A B l r) Γ) :
    ∃ c, pairCall N s Γ A B xs = some c ∧ Delivered N (entry P special) L moves c := by
  have check := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at check
  rw [Normal] at shape
  obtain ⟨a,ha,va⟩ := slotEvidence h.typed h.valid shape.1
  obtain ⟨b,hb,vb⟩ := slotEvidence h.typed h.valid shape.2.1
  obtain ⟨d,hd,vd⟩ := slotEvidence h.typed h.valid check.1.1
  obtain ⟨c,exec,done⟩ := call_correct ok (A := onBoard s.now w.rep w.nums (A.conj B))
    vd (Valid.conj va vb)
  exact ⟨c,by simp [pairCall,ha,hb,hd,exec],done⟩

theorem objStep (ok : run N (seed N) moves = some s)
    (h : Active P special N L s (.instanceAt A i l) Γ w xs pc)
    (shape : Normal (.instanceAt A i l) Γ) :
    ∃ c, objCall N s Γ A i w xs = some c ∧ Delivered N (entry P special) L moves c := by
  have check := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff,decide_eq_true_eq] at check
  rw [Normal] at shape
  obtain ⟨a,ha,va⟩ := slotEvidence h.typed h.valid shape.1
  obtain ⟨d,hd,vd⟩ := slotEvidence h.typed h.valid check.1.2
  have bound : w.rep i < s.now.dots.length := by
    unfold Frame.rep
    rw [List.getD,List.getElem?_eq_getElem check.1.1]
    exact h.fit.1 _ (List.getElem_mem check.1.1)
  have pos : Valid N (entry P special) L s (onBoard s.now w.rep w.nums A.ex)
      (.witness (w.rep i) a) := by
    apply Valid.ex bound
    unfold onBoard at va
    rw [actual_inst] at va
    rw [actual_ex (key s.now.dots.length s.now.graph.same ∘ w.rep) w.nums A rfl]
    exact va
  obtain ⟨c,exec,done⟩ := call_correct ok vd pos
  exact ⟨c,by simp [objCall,ha,hd,exec],done⟩

theorem numStep (ok : run N (seed N) moves = some s)
    (h : Active P special N L s (.instanceN A t l) Γ w xs pc)
    (shape : Normal (.instanceN A t l) Γ) :
    ∃ c, numCall N s Γ A t w xs = some c ∧ Delivered N (entry P special) L moves c := by
  have check := h.checked
  simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at check
  rw [Normal] at shape
  obtain ⟨a,ha,va⟩ := slotEvidence h.typed h.valid shape.1
  obtain ⟨d,hd,vd⟩ := slotEvidence h.typed h.valid check.1.2
  have pos : Valid N (entry P special) L s (onBoard s.now w.rep w.nums A.exN)
      (.number (t.eval w.nums) a) := by
    apply Valid.exN
    unfold onBoard at va
    rw [actual_instN] at va
    rw [actual_exN (key s.now.dots.length s.now.graph.same ∘ w.rep) w.nums A rfl]
    exact va
  obtain ⟨c,exec,done⟩ := call_correct ok vd pos
  exact ⟨c,by simp [numCall,ha,hd,exec],done⟩

theorem lower_height (d : Tree) (Γ : Ctx) : height (lower d Γ) ≤ 3 * height d := by
  induction d generalizing Γ <;> simp only [lower,height] <;> try omega
  case split A B l r left right =>
    have := left (A.neg :: Γ)
    have hr := right (B.neg :: Γ)
    omega
  case cut A l r left right =>
    have := left (A :: Γ)
    have hr := right (A.neg :: Γ)
    omega
  case keep Δ _ ih => have := ih Δ; omega
  case doubleNeg A _ ih => have := ih (A :: Γ); omega
  case unpack A B _ ih => have := ih (A :: B :: Γ); omega
  case witness A _ ih => have := ih (A :: Γ.map F.lift); omega
  case witnessN A _ ih => have := ih (A :: Γ.map F.liftN); omega
  case instanceAt A j _ ih => have := ih ((A.inst j).neg :: Γ); omega
  case instanceN A u _ ih => have := ih ((A.instN u).neg :: Γ); omega

end TimeTravelZF.Aux.Replay
