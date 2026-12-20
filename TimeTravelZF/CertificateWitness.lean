import TimeTravelZF.CertificateSubstitution

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP Substitution
variable {n : Nat} {Γ : List (Formula n)} {A : Formula (n+1)} {B : Formula n}
  {s : P} {p d j : Nat}

def witness := lhs data
def witnessTest := expect (Expression.valid.apply₂ witness width) yes
def applyTest :=
  let body := rhs (consequent right)
  both witnessTest (both (expect right (here (tagNode 4 body)))
    (expect goal (instantiate.apply₂ body witness)))
def packTest := both witnessTest (both (expect (lhs goal) (constNat 2 5))
  (expect right (here (instantiate.apply₂ (rhs goal) witness))))

theorem witnessPass : Pass witnessTest s Γ B j d ↔ ∃ t : Term n, fstN d = term t := by
  rw [witnessTest,comparison,app₂,witness,lhsValue,dataEval,widthEval,yes,eval_constNat,
    Expression.validIff]

theorem applicationPass : Pass applyTest s Γ B j d ↔
    (∃ t : Term n, fstN d = term t) ∧
    out s (sndN d) = conclusion n (context Γ) (node 4 (source (out s (sndN d)))) ∧
    formula B = instantiate.eval (two (source (out s (sndN d))) (fstN d)) := by
  simp only [applyTest,bothPass,witnessPass,comparison,rightEval,hereValue,tagValue,
    app₂,witness,lhsValue,rhsValue,consequent,dataEval,goalEval,source]

theorem allChild {z : Nat} (ih : Before s (annotated Γ B j d))
    (h : out s (sndN d) = conclusion n (context Γ) (node 4 z)) :
    ∃ C : Formula (n+1), z = formula C ∧ Derives (sndN d) Γ (.all C) := by
  rcases ih _ lessRight with fail | ⟨k,Ξ,H,r,t⟩
  · exact False.elim (node_ne_nil _ _ (h.symm.trans fail))
  obtain ⟨rfl,u⟩ := splitNode (h.symm.trans r)
  have ce := Scan.contextUnique _ _ (splitNode u).1
  subst Ξ
  have e := (splitNode u).2
  obtain ⟨C,rfl⟩ := allForm H (by rw [← e,fstNode])
  exact ⟨_,(splitNode e).2,t⟩

theorem packData {x : Nat} {h : PRA.Proof Γ B}
    (a : fstN d = x) (b : sndN d = arithmetic h) : d = node x (arithmetic h) := by
  have nz : d ≠ 0 := by intro e; rw [e,sndZero] at b; exact positive b.symm
  exact (fields d nz).trans (by rw [a,b])

theorem safeApply : Safe 6 applyTest := by
  intro m Δ D f x ih hit
  obtain ⟨⟨t,e⟩,u,v⟩ := applicationPass.mp hit
  obtain ⟨C,h,d,r⟩ := allChild ih u
  rw [e,h,instantiateEq] at v
  have eq := formulaUnique _ _ v
  subst D
  exact ⟨.allElim t d,congrArg (annotated Δ _ 6) (packData e r)⟩

theorem emitApply (x : Term n) (u : out s p = sequent Γ (.all A)) :
    Pass applyTest s Γ (A.instantiate x) 6 (node (term x) p) := by
  rw [applicationPass,fstNode,sndNode,u]
  refine ⟨⟨x,rfl⟩,?_,?_⟩
  · simp only [sequent,formula,source,sndNode,conclusion]
  · simp only [sequent,formula,source,sndNode,instantiateEq]

theorem packingPass : Pass packTest s Γ B j d ↔
    (∃ t : Term n, fstN d = term t) ∧ fstN (formula B) = 5 ∧
    out s (sndN d) = conclusion n (context Γ)
      (instantiate.eval (two (sndN (formula B)) (fstN d))) := by
  simp only [packTest,bothPass,witnessPass,comparison,hereValue,rightEval,app₂,witness,
    lhsValue,rhsValue,dataEval,goalEval,eval_constNat]

theorem exForm (C : Formula n) (h : fstN (formula C) = 5) :
    ∃ E : Formula (n+1), C = .ex E := by
  cases C <;> simp only [formula,fstNode] at h <;> try contradiction
  exact ⟨_,rfl⟩

theorem safePack : Safe 12 packTest := by
  intro m Δ D f x ih hit
  obtain ⟨⟨t,e⟩,u,v⟩ := packingPass.mp hit
  obtain ⟨C,rfl⟩ := exForm D u
  rw [formula,sndNode,e,instantiateEq] at v
  obtain ⟨d,r⟩ := child (Γ := Δ) (B := C.instantiate t) ih lessRight v
  exact ⟨.exIntro t d,congrArg (annotated Δ _ 12) (packData e r)⟩

theorem emitPack (x : Term n) (u : out s p = sequent Γ (A.instantiate x)) :
    Pass packTest s Γ (.ex A) 12 (node (term x) p) := by
  rw [packingPass,fstNode,sndNode,u,formula,fstNode,sndNode,instantiateEq]
  exact ⟨⟨x,rfl⟩,rfl,rfl⟩

end TimeTravelZF.Arithmetic.Certificate.Base