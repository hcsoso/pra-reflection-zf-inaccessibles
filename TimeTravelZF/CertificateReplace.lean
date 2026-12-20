import TimeTravelZF.CertificateInduction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base.Substitutions
open PRLogic Program Stopping Coding Scan.MP
variable (U : Substitutions)
variable {n : Nat} {Γ : List (Formula n)} {A : Formula (n+1)} {B : Formula n}
  {s : P} {p q d j : Nat}

def eqRow := fetch (lhs (rhs data))
def origin := fetch (rhs (rhs data))
def pairBody := consequent eqRow
def replaceTest :=
  let a := lhs data
  let x := first pairBody
  let y := second pairBody
  both (expect (Sentence.valid.apply₂ a fresh) yes)
    (both (expect eqRow (here (binary 1 x y)))
      (both (expect origin (here (U.inst.apply₂ a x)))
        (expect goal (U.inst.apply₂ a y))))

def P₁ (d : Nat) := fstN (sndN d)
def P₂ (d : Nat) := sndN (sndN d)
def X (r : Nat) := fstN (sndN (sndN (sndN r)))
def Y (r : Nat) := sndN (sndN (sndN (sndN r)))

theorem before₁ : P₁ d < annotated Γ B j d :=
  Nat.lt_of_le_of_lt (Nat.le_trans (unpair_fst_le _) (Nat.sub_le _ _)) lessRight
theorem before₂ : P₂ d < annotated Γ B j d :=
  Nat.lt_of_le_of_lt (Nat.le_trans (unpair_snd_le _) (Nat.sub_le _ _)) lessRight

theorem eqEval : eqRow.eval (ρ s Γ B j d) = out s (P₁ d) :=
  fetchEval (by rw [lhsValue,rhsValue,dataEval]; rfl) before₁
theorem originEval : origin.eval (ρ s Γ B j d) = out s (P₂ d) :=
  fetchEval (by rw [rhsValue,rhsValue,dataEval]; rfl) before₂

theorem replacePass : Pass U.replaceTest s Γ B j d ↔
    (∃ C : Formula (n+1), fstN d = formula C) ∧
    out s (P₁ d) = conclusion n (context Γ) (node 1
      (node (X (out s (P₁ d))) (Y (out s (P₁ d))))) ∧
    out s (P₂ d) = conclusion n (context Γ)
      (U.inst.eval (two (fstN d) (X (out s (P₁ d))))) ∧
    formula B = U.inst.eval (two (fstN d) (Y (out s (P₁ d)))) := by
  simp only [replaceTest,bothPass,comparison,app₂,binaryValue,hereValue,pairBody,consequent,
    first,second,lhsValue,rhsValue,eqEval,originEval,goalEval,dataEval,freshValue,
    yes,eval_constNat,Sentence.validIff,X,Y]

theorem eqChild {x y : Nat} (ih : Before s (annotated Γ B j d))
    (h : out s (P₁ d) = conclusion n (context Γ) (node 1 (node x y))) :
    ∃ t u : Term n, x = term t ∧ y = term u ∧ Derives (P₁ d) Γ (.eq t u) := by
  rcases ih _ before₁ with fail | ⟨k,Ξ,H,r,t⟩
  · exact False.elim (node_ne_nil _ _ (h.symm.trans fail))
  obtain ⟨rfl,z⟩ := splitNode (h.symm.trans r)
  have ce := Scan.contextUnique _ _ (splitNode z).1
  subst Ξ
  obtain ⟨a,b,rfl,l,u⟩ := equalityShape _ (splitNode z).2.symm
  exact ⟨a,b,l,u,t⟩

theorem safeReplace : Safe 14 U.replaceTest := by
  intro m Δ D f z ih hit
  obtain ⟨⟨C,c⟩,pair,u,v⟩ := U.replacePass.mp hit
  obtain ⟨x,y,hx,hy,t,et⟩ := eqChild ih pair
  rw [c,hx,U.instEq] at u
  rw [c,hy,U.instEq] at v
  have eq := formulaUnique _ _ v
  subst D
  obtain ⟨r,er⟩ := child (Γ := Δ) (B := C.instantiate x) ih before₂ u
  have nz : sndN z ≠ 0 := by
    intro e
    rw [P₁,e,fstZero] at et
    exact positive et.symm
  have live : z ≠ 0 := by intro e; exact nz (by rw [e,sndZero])
  have ep : sndN z = node (arithmetic t) (arithmetic r) := packData et er
  have enc := fields z live
  rw [c,ep] at enc
  exact ⟨.replace C t r,congrArg (annotated Δ _ 14) enc⟩

theorem emitReplace {x y : Term n} (l : out s p = sequent Γ (.eq x y))
    (r : out s q = sequent Γ (A.instantiate x)) :
    Pass U.replaceTest s Γ (A.instantiate y) 14 (node (formula A) (node p q)) := by
  rw [replacePass]
  simp only [P₁,P₂,fstNode,sndNode,l,r]
  refine ⟨⟨A,rfl⟩,?_⟩
  simp only [X,Y,sequent,formula,fstNode,sndNode,conclusion,U.instEq,and_self]

end TimeTravelZF.Arithmetic.Certificate.Base.Substitutions