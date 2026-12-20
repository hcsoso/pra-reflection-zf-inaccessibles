import TimeTravelZF.CertificateEquationInverse

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base.Equations
open PRLogic Program Stopping Coding Scan.MP PRA
variable {n : Nat} {Γ : List (Formula n)} {B : Formula n} {s : P} {j d : Nat}

def test := both (expect (lhs goal) (constNat 2 1))
  (expect (result.apply₂ (first goal) data) (second goal))

theorem passes : Pass test s Γ B j d ↔ fstN (formula B) = 1 ∧
    R (fstN (sndN (formula B))) d = sndN (sndN (formula B)) := by
  simp only [test,bothPass,comparison,app₂,first,second,lhsValue,rhsValue,
    goalEval,dataEval,eval_constNat,R]

theorem equalityForm (F : Formula n) (h : fstN (formula F) = 1) :
    ∃ x y : Term n, F = .eq x y := by
  cases F <;> simp only [formula,fstNode] at h <;> try contradiction
  exact ⟨_,_,rfl⟩

theorem safe : Safe 8 test := by
  intro m Δ D f x _ hit
  obtain ⟨l,r⟩ := passes.mp hit
  obtain ⟨a,b,rfl⟩ := equalityForm D l
  rw [formula,sndNode,fstNode,sndNode] at r
  obtain ⟨e,rfl⟩ := inverse a r
  exact ⟨.equation e,rfl⟩

theorem emitEquation (h : Equation B) : Pass test s Γ B 8 (equation h) := by
  rw [passes]
  cases h <;> rw [formula,fstNode,sndNode,fstNode,sndNode,termApp,resultApp,equation] <;>
    refine ⟨rfl,?_⟩
  · rw [zeroValue]; rfl
  · rw [projValue]; rfl
  · rw [compValue]; rfl
  · rw [recValue,zeroTerm]
    rfl
  · rw [recValue,nextValue]
    simp only [show (4 : Nat) ≠ 3 by decide,↓reduceIte]
    split
    · rfl
    next h => exact False.elim (h (cutSucc _))

end TimeTravelZF.Arithmetic.Certificate.Base.Equations