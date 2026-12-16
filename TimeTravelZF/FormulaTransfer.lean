import TimeTravelZF.QuantifierTransfer

/-! Structural recursion on arithmetic formulas, including formulas
with unused parameters and nested existential quantifiers. -/
set_option autoImplicit false

namespace TimeTravelZF.Aux.ArithTransfer
open F Der Rows
open TimeTravelZF.Aux.Union (tail)

variable {A B : Signed.Formula}

def negativeProof (p : FormulaProof A) : FormulaProof (.neg A) where
  read := by
    intro n m k Γ σ h ht hk l a b
    apply doubleNeg (A := numeric σ A) b
    exact p.give (h.cons _) ht hk (List.mem_cons_of_mem _ l)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ a)
  give := by
    intro n m k Γ σ h ht hk l a b
    apply doubleNeg (A := object k A) b
    exact p.read (h.cons _) ht hk (List.mem_cons_of_mem _ l)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ a)

def conjunctionProof (p : FormulaProof A) (q : FormulaProof B) : FormulaProof (.conj A B) where
  read := by
    intro n m k Γ σ h ht hk l a b
    simp only [Signed.Formula.arity, Nat.max_le] at ht
    apply unpack (A := object k A) (B := object k B) a
    apply split (A := numeric σ A) (B := numeric σ B) (tail b)
    · exact p.read (((h.cons _).cons _).cons _) ht.1 hk (List.mem_cons_of_mem _ (tail l))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    · exact q.read (((h.cons _).cons _).cons _) ht.2 hk (List.mem_cons_of_mem _ (tail l))
        (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
  give := by
    intro n m k Γ σ h ht hk l a b
    simp only [Signed.Formula.arity, Nat.max_le] at ht
    apply unpack (A := numeric σ A) (B := numeric σ B) a
    apply split (A := object k A) (B := object k B) (tail b)
    · exact p.give (((h.cons _).cons _).cons _) ht.1 hk (List.mem_cons_of_mem _ (tail l))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
    · exact q.give (((h.cons _).cons _).cons _) ht.2 hk (List.mem_cons_of_mem _ (tail l))
        (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)

def formulas : (A : Signed.Formula) → FormulaProof A
  | .atom (.eq a b) => atomProof .equality a b
  | .atom (.lt a b) => atomProof .membership a b
  | .neg A => negativeProof (formulas A)
  | .conj A B => conjunctionProof (formulas A) (formulas B)
  | .ex A => existentialProof (formulas A)

end TimeTravelZF.Aux.ArithTransfer
