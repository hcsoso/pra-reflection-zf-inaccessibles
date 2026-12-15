import TimeTravelZF.SchemaProgram
import TimeTravelZF.ArithmeticCodes

/-! Build the code of a fixed pure formula from its tree. Only constructor
tags and variable indices have to be written out as unary constants. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.Program
open ZF (Formula)

def fixedZF (m : Nat) : Formula → Program m
  | .eq i j => nodeCode.apply₂ (constNat m 0) (pairCode.apply₂ (constNat m i) (constNat m j))
  | .mem i j => nodeCode.apply₂ (constNat m 1) (pairCode.apply₂ (constNat m i) (constNat m j))
  | .neg A => nodeCode.apply₂ (constNat m 2) (fixedZF m A)
  | .conj A B => nodeCode.apply₂ (constNat m 3) (pairCode.apply₂ (fixedZF m A) (fixedZF m B))
  | .ex A => nodeCode.apply₂ (constNat m 4) (fixedZF m A)

theorem eval_fixedZF {m : Nat} (A : Formula) (ρ : Fin m → Nat) :
    (fixedZF m A).eval ρ = A.code := by
  induction A <;>
    simp only [fixedZF, Formula.code, app₂, eval_constNat, eval_pairCode, eval_nodeCode, *]

end TimeTravelZF.Arithmetic.Program
