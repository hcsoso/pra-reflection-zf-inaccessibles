import TimeTravelZF.CertificateQF

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP PRA

structure Substitutions where
  inst : Program 2
  next : Program 1
  instEq : ∀ {n : Nat} (A : Formula (n+1)) (x : Term n),
    inst.eval (two (formula A) (term x)) = formula (A.instantiate x)
  nextEq : ∀ {n : Nat} (A : Formula (n+1)),
    next.eval (Fin.cases (formula A) Fin.elim0) = formula (atSuccessor A)

def substPrograms : Substitutions :=
  ⟨Substitution.instantiate,Substitution.successor,Substitution.instantiateEq,Substitution.successorEq⟩

namespace Substitutions
variable (U : Substitutions)
variable {n : Nat} {Γ : List (Formula n)} {A : Formula (n+1)} {B : Formula n}
  {s : P} {p q d j : Nat}

def inductionTest :=
  let a := rhs goal
  both (expect (lhs goal) (constNat 2 4)) (both (expect (qTest.apply₁ a) yes)
    (both (expect left (here (U.inst.apply₂ a (constNat 2 (term (Term.zero : Term 0))))))
      (expect right (line fresh outer (binary 3 a (U.next.apply₁ a))))))

theorem inductionPass : Pass U.inductionTest s Γ B j d ↔
    fstN (formula B) = 4 ∧ Q (sndN (formula B)) = 1 ∧
    out s (fstN d) = conclusion n (context Γ)
      (U.inst.eval (two (sndN (formula B)) (term (Term.zero : Term 0)))) ∧
    out s (sndN d) = conclusion (n+1) (context (Γ.map Formula.weaken))
      (node 3 (node (sndN (formula B)) (U.next.eval (Fin.cases (sndN (formula B)) Fin.elim0)))) := by
  simp only [inductionTest,bothPass,comparison,hereValue,lineValue,binaryValue,app₁,app₂,
    lhsValue,rhsValue,yes,eval_constNat,goalEval,leftEval,rightEval,freshValue,outerValue]
  rfl

theorem onAll : Pass U.inductionTest s Γ (.all A) j d ↔
    QuantifierFree A ∧ out s (fstN d) = sequent Γ (A.instantiate .zero) ∧
    out s (sndN d) = sequent (Γ.map Formula.weaken) (.imp A (atSuccessor A)) := by
  rw [inductionPass,formula,fstNode,sndNode,qIff,← zeroTerm (n := n),U.instEq,U.nextEq]
  simp only [sequent,formula,conclusion,true_and]

theorem safeInduction : Safe 17 U.inductionTest := by
  intro m Δ D f x ih hit
  obtain ⟨C,rfl⟩ := allForm _ (U.inductionPass.mp hit).1
  obtain ⟨free,u,v⟩ := U.onAll.mp hit
  obtain ⟨l,el⟩ := child ih lessLeft u
  obtain ⟨r,er⟩ := child ih lessRight v
  have nz : x ≠ 0 := by intro z; rw [z,fstZero] at el; exact positive el.symm
  have eq := fields x nz
  rw [el,er] at eq
  exact ⟨.induction C free l r,congrArg (annotated Δ (.all C) 17) eq⟩

theorem emitInduction (free : QuantifierFree A)
    (l : out s p = sequent Γ (A.instantiate .zero))
    (r : out s q = sequent (Γ.map Formula.weaken) (.imp A (atSuccessor A))) :
    Pass U.inductionTest s Γ (.all A) 17 (node p q) := by
  rw [onAll,fstNode,sndNode]
  exact ⟨free,l,r⟩

end Substitutions
end TimeTravelZF.Arithmetic.Certificate.Base