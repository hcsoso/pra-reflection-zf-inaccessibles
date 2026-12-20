import TimeTravelZF.CertificateImplication
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP
variable {n : Nat} {Γ : List (Formula n)} {A B : Formula n} {s : P} {p q d j : Nat}

def andTest := both (expect (lhs goal) (constNat 2 2))
  (both (expect left (here (first goal))) (expect right (here (second goal))))
def fstTest := expect single (here (binary 2 goal (second (consequent single))))
def sndTest := expect single (here (binary 2 (first (consequent single)) goal))

theorem andPass : Pass andTest s Γ B j d ↔
    fstN (formula B) = 2 ∧
    out s (fstN d) = conclusion n (context Γ) (fstN (sndN (formula B))) ∧
    out s (sndN d) = conclusion n (context Γ) (sndN (sndN (formula B))) := by
  simp only [andTest,bothPass,comparison,leftEval,rightEval,hereValue,first,second,lhsValue,
    rhsValue,goalEval,eval_constNat]

theorem andForm (C : Formula n) (h : fstN (formula C) = 2) :
    ∃ A B : Formula n, C = .conj A B := by
  cases C <;> simp only [formula,fstNode] at h <;> try contradiction
  exact ⟨_,_,rfl⟩

theorem safeAnd : Safe 11 andTest := by
  intro m Δ D f x ih hit
  obtain ⟨tag,u,v⟩ := andPass.mp hit
  obtain ⟨C,E,rfl⟩ := andForm D tag
  simp only [formula,sndNode,fstNode] at u v
  obtain ⟨l,el⟩ := child (Γ := Δ) (B := C) ih lessLeft u
  obtain ⟨r,er⟩ := child (Γ := Δ) (B := E) ih lessRight v
  have nz : x ≠ 0 := by intro e; rw [e,fstZero] at el; exact positive el.symm
  have eq := fields x nz
  rw [el,er] at eq
  exact ⟨.conjIntro l r,congrArg (annotated Δ (.conj C E) 11) eq⟩

theorem emitAnd (u : out s p = sequent Γ A) (v : out s q = sequent Γ B) :
    Pass andTest s Γ (.conj A B) 11 (node p q) := by
  rw [andPass]
  simp only [formula,fstNode,sndNode,u,v]
  exact ⟨trivial,rfl,rfl⟩

theorem andChild {x y : Nat} (ih : Before s (annotated Γ B j d))
    (h : out s d = conclusion n (context Γ) (node 2 (node x y))) :
    ∃ C E : Formula n, x = formula C ∧ y = formula E ∧ Derives d Γ (.conj C E) := by
  rcases ih _ lessData with fail | ⟨k,Ξ,H,r,t⟩
  · exact False.elim (node_ne_nil _ _ (h.symm.trans fail))
  obtain ⟨rfl,z⟩ := splitNode (h.symm.trans r)
  have ce := Scan.contextUnique _ _ (splitNode z).1
  subst Ξ
  have eq := (splitNode z).2
  have tag : fstN (formula H) = 2 := by rw [← eq,fstNode]
  obtain ⟨C,E,rfl⟩ := andForm H tag
  rw [formula] at eq
  have u := splitNode (splitNode eq).2
  exact ⟨C,E,u.1,u.2,t⟩

theorem fstPass : Pass fstTest s Γ B j d ↔
    out s d = conclusion n (context Γ)
      (node 2 (node (formula B) (sndN (sndN (sndN (sndN (out s d))))))) := by
  simp only [fstTest,comparison,hereValue,binary,tagValue,stackValue,second,consequent,
    rhsValue,singleEval,goalEval]

theorem sndPass : Pass sndTest s Γ B j d ↔
    out s d = conclusion n (context Γ)
      (node 2 (node (fstN (sndN (sndN (sndN (out s d))))) (formula B))) := by
  simp only [sndTest,comparison,hereValue,binary,tagValue,stackValue,first,consequent,
    lhsValue,rhsValue,singleEval,goalEval]

theorem safeFst : Safe 3 fstTest := by
  intro m Δ D f x ih hit
  obtain ⟨C,E,u,_,l,e⟩ := andChild ih (fstPass.mp hit)
  have eq := formulaUnique _ _ u
  subst C
  exact ⟨.conjLeft l,congrArg (annotated Δ D 3) e⟩

theorem safeSnd : Safe 4 sndTest := by
  intro m Δ D f x ih hit
  obtain ⟨C,E,_,u,l,e⟩ := andChild ih (sndPass.mp hit)
  have eq := formulaUnique _ _ u
  subst E
  exact ⟨.conjRight l,congrArg (annotated Δ D 4) e⟩

theorem emitFst (u : out s p = sequent Γ (.conj A B)) : Pass fstTest s Γ A 3 p := by
  rw [fstPass,u]; simp only [sequent,formula,sndNode,conclusion]

theorem emitSnd (u : out s p = sequent Γ (.conj A B)) : Pass sndTest s Γ B 4 p := by
  rw [sndPass,u]; simp only [sequent,formula,fstNode,sndNode,conclusion]

end TimeTravelZF.Arithmetic.Certificate.Base