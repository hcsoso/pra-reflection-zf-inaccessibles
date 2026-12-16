import TimeTravelZF.TermInputs

/-! Two trace deductions for each operation suffice at every depth
of nesting. No distinctness of the result and input slots is assumed. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.ArithTransfer
open F Der Rows Trace
open TimeTravelZF.Aux.Union (tail)

variable {a b : Num} {o : Op}

theorem binaryValue (o : Op) (d z : Nat) (a b : Num) :
    value d z (o.result a b) = twoValues d a b (o.rel.test 1 0 (z+2)) := by
  cases o <;> rfl

theorem binaryArity (o : Op) (a b : Num) :
    (o.result a b).arity = max a.arity b.arity := by cases o <;> rfl

def binaryProof (read : o.Extract) (give : o.Construct)
    (l : TermProof a) (r : TermProof b) : TermProof (o.result a b) where
  read := by
    intro n m k d z Γ σ h ht hz pos bad
    rw [binaryArity, Nat.max_le] at ht
    rw [binaryValue] at pos
    apply readTwo l r h ht.1 ht.2 pos
    have deny := upMem (upMem bad)
    simp only [lift, rename, renameRep, Op.subResult] at deny
    exact read (h.termWidth a ht.1) (h.termWidth b ht.2) (x := 1) (y := 0) (z := z+2)
      (by omega) (by omega) (by omega) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (tail (List.mem_cons_self ..))
      (List.mem_cons_of_mem _ (tail deny))
  give := by
    intro n m k d z Γ σ h ht hz pos bad
    rw [binaryArity, Nat.max_le] at ht
    rw [binaryValue] at bad
    apply giveTwo l r h ht.1 ht.2 bad
    have rep := upMem (upMem pos)
    rw [liftRep, liftRep, Op.subResult] at rep
    exact give (h.termWidth a ht.1) (h.termWidth b ht.2) (x := 1) (y := 0) (z := z+2)
      (by omega) (by omega) (by omega) (List.mem_cons_self ..)
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_of_mem _ (tail rep))
      (tail (List.mem_cons_self ..))

def terms : (t : Num) → TermProof t
  | .var i => variableProof i
  | .zero => zeroProof
  | .succ a => successorProof (terms a)
  | .add a b => binaryProof Op.extractAddition Op.addition (terms a) (terms b)
  | .mul a b => binaryProof Op.extractMultiplication Op.multiplication (terms a) (terms b)

end TimeTravelZF.Aux.ArithTransfer
