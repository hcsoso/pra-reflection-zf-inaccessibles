import TimeTravelZF.CertificateComplete
import TimeTravelZF.BoundaryTIProvenanceFrozenReflection

/-! Checked numerical certificates for individual reflection instances.
This is an external construction in Lean. The internal verification of
a primitive recursive generator requires an additional PRA deduction. -/
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Checked
open Arithmetic Arithmetic.Certificate Arithmetic.Stopping
open Provenance.Frozen.Registers (arithmeticReflection)

def checker (k : Nat) : Program 3 := verify (language k)
def statement (k m : Nat) (A : Signed.Formula) := formula (Theory.reflection k m A)

theorem checkerIff (k m : Nat) (A : Signed.Formula) (p : Nat) :
    (checker k).eval (three 0 (statement k m A) p) = 1 ↔
    ∃ d : HistoryInduction.Proof (language k) [] (Theory.reflection k m A), p = deduction d :=
  verifyIff (language k) _ _

def certificate (k m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  deduction (arithmeticReflection k A ok)

theorem accepted (k m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    (checker k).eval (three 0 (statement k m A) (certificate k m A ok)) = 1 :=
  verifyProof (arithmeticReflection k A ok)

def fromCode (k m e : Nat) :=
  match Signed.Formula.decode e with
  | none => 0
  | some A => if ok : A.arity ≤ m then certificate k m A ok else 0

theorem fromCodeEq (k m : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    fromCode k m A.code = certificate k m A ok := by
  rw [fromCode,Signed.Formula.decode_code]
  simp only [ok,↓reduceDIte]

theorem checkedAt (k m e : Nat) (valid : Signed.FormArithAt m e = true) :
    ∃ A : Signed.Formula, A.code = e ∧ A.arity ≤ m ∧
      (checker k).eval (three 0 (statement k m A) (fromCode k m e)) = 1 := by
  obtain ⟨A,rfl,ok⟩ := Signed.formArithAt_iff.mp valid
  exact ⟨A,rfl,ok,by rw [fromCodeEq k m A ok]; exact accepted k m A ok⟩

end TimeTravelZF.Inaccessible.Induction.Checked