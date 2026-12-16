import TimeTravelZF.ReplayDriver
import TimeTravelZF.ConcreteReplay

/-! Deterministic extraction of one move per time index from variable
length instruction blocks. The remaining handlers are explicit hypotheses.
These are Lean theorems about evaluation, not object-language PRA proofs. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay
open Game Arithmetic Arithmetic.Stopping Coding Prefixes

def iterate (extra : Handler) (d : Tree) (N : Nat) : Nat → Config
  | 0 => initialConfig N d
  | i+1 =>
    let z := iterate extra d N i
    (block extra (cutTable d) N z).getD z

def proposed (extra : Handler) (d : Tree) (N i : Nat) : Move :=
  (iterate extra d N (i+1)).history[i]?.getD (.draw 0 1)

def stream (extra : Handler) (N p i : Nat) : Move :=
  match compiled p with
  | none => .draw 0 1
  | some d => proposed extra d N i

/-- A local obligation at an instruction outside the direct dispatcher. -/
def Remaining (extra : Handler) (test : EntryTest) (d : Tree) (N : Nat) :=
  ∀ z, StateOK (cutTable d) test N z → deferred z.control = true →
    ExtStep (cutTable d) test N z (extra (cutTable d) N z)

variable {extra : Handler} {test : EntryTest} {d : Tree} {N : Nat}

theorem stages (program : ProgramOK (cutTable d) N)
    (start : StateOK (cutTable d) test N (initialConfig N d))
    (complete : Remaining extra test d N) (i : Nat) :
    StateOK (cutTable d) test N (iterate extra d N i) ∧
    i ≤ (iterate extra d N i).history.length ∧
    first (proposed extra d N) i = (iterate extra d N i).history.take i := by
  induction i with
  | zero => exact ⟨start,Nat.zero_le _,rfl⟩
  | succ i ih =>
    obtain ⟨ok,len,prefixEq⟩ := ih
    obtain ⟨u,out,good,⟨batch,nonempty,extend⟩,_⟩ :=
      block_progress program ok (complete _ ok)
    have next : iterate extra d N (i+1) = u := by rw [iterate,out]; rfl
    have bound : i < u.history.length := by
      rw [extend,List.length_append]
      exact Nat.lt_of_le_of_lt len (Nat.lt_add_of_pos_right (List.length_pos_iff.mpr nonempty))
    rw [next]
    refine ⟨good,bound,?_⟩
    have old : u.history.take i = (iterate extra d N i).history.take i := by
      rw [extend,List.take_append_of_le_length len]
    have value : proposed extra d N i = u.history[i] := by
      rw [proposed,next,List.getElem?_eq_getElem bound]
      rfl
    rw [List.take_succ_eq_append_getElem bound,old,← prefixEq,← value]
    simp [first,List.range_succ]

theorem allPrefixes {p : Nat} (ok : Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1)
    (code : compiled p = some d) (budget : cutBudget d ≤ N)
    (complete : Remaining extra test d N) (i : Nat) :
    Legal N (first (stream extra N p) i) := by
  obtain ⟨t,read,init⟩ := compiled_start p ok
  cases Option.some.inj (read.symm.trans code)
  obtain ⟨positive,program,start⟩ := init N budget
  obtain ⟨good,_,eq⟩ := stages program (start test) complete i
  have same : stream extra N p = proposed extra d N := by
    funext j
    simp [stream,read]
  rw [same,eq]
  apply closed _ _ ((iterate extra d N i).history.drop i)
  rw [List.take_append_drop]
  exact ⟨positive,_,good.play⟩

/-- Connect the conditional prefix result to the existing arithmetic
stopping formula. Both the numerical implementation and the remaining
instruction proofs must be supplied before this applies unconditionally. -/
theorem reject_if (f : Program 3) (extra : Handler) (test : EntryTest)
    (implements : ∀ N p i, f.eval (three N p i) = (stream extra N p i).code)
    (finish : ∀ p d, Program.refuteZF.eval (Fin.cases p Fin.elim0) = 1 →
      compiled p = some d → ∃ N, cutBudget d ≤ N ∧ Remaining extra test d N)
    (stops : (stop (onHistories boardMoves.legal) f).Holds Fin.elim0) :
    ∀ p, Program.refuteZF.eval (Fin.cases p Fin.elim0) ≠ 1 := by
  intro p ok
  obtain ⟨d,code,init⟩ := compiled_start p ok
  obtain ⟨N,budget,complete⟩ := finish p d ok code
  obtain ⟨i,illegal⟩ :=
    (stream_correct f (stream extra) implements).mp stops N p (init N budget).1
  exact illegal (allPrefixes ok code budget complete i)

end TimeTravelZF.Aux.Replay
