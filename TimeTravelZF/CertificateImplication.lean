import TimeTravelZF.CertificateRows

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP
variable {n : Nat} {Γ : List (Formula n)} {A B : Formula n} {s : P} {p q d j : Nat}

def introTest := expect (Scan.discharge.apply₁ single) header
def absurdTest := expect single (here (constNat 2 (node 0 0)))
def mpTest := expect (combine.apply₃ (consequent right) left right) header

theorem introPass : Pass introTest s Γ B j d ↔
    Scan.discharge.eval (Fin.cases (out s d) Fin.elim0) = sequent Γ B := by
  rw [introTest,comparison,app₁,singleEval,headEval]

theorem safeIntro : Safe 1 introTest := by
  intro m Δ D f x ih hit
  rw [introPass] at hit
  rcases ih x lessData with fail | ⟨k,Ξ,H,r,h,e⟩
  · rw [fail,Scan.dischargeZero] at hit
    exact False.elim (node_ne_nil _ _ hit.symm)
  rw [r] at hit
  cases Ξ with
  | nil =>
    have z : Scan.discharge.eval (Fin.cases (sequent [] H) Fin.elim0) = 0 :=
      Scan.dischargeNil k _
    exact False.elim (node_ne_nil _ _ (hit.symm.trans z))
  | cons C Ξ =>
    have v : sequent Ξ (.imp C H) = sequent Δ D :=
      (Scan.dischargeCons k (formula C) (context Ξ) (formula H)).symm.trans hit
    obtain ⟨rfl,t⟩ := splitNode v
    have ce := Scan.contextUnique _ _ (splitNode t).1
    have de := formulaUnique _ _ (splitNode t).2
    subst Ξ D
    exact ⟨.impIntro h,by rw [e,arithmetic]⟩

theorem emitIntro (h : out s p = sequent (A :: Γ) B) :
    Pass introTest s Γ (.imp A B) 1 p := by
  rw [introPass,h]
  exact Scan.dischargeCons _ _ _ _

theorem absurdPass : Pass absurdTest s Γ B j d ↔ out s d = sequent Γ .falsum := by
  rw [absurdTest,comparison,singleEval,hereValue,eval_constNat]
  rfl

theorem safeAbsurd : Safe 9 absurdTest := by
  intro m Δ D f x ih hit
  obtain ⟨h,e⟩ := child ih lessData (absurdPass.mp hit)
  exact ⟨.absurd h,by rw [e,arithmetic]⟩

theorem positive {h : PRA.Proof Γ B} : arithmetic h ≠ 0 := by
  cases h <;> simp only [arithmetic] <;> try exact node_ne_nil _ _
  rename_i d
  cases d <;> simp only [logic] <;> exact node_ne_nil _ _

theorem mpPass : Pass mpTest s Γ B j d ↔
    combine.eval (three (sndN (sndN (out s (sndN d)))) (out s (fstN d))
      (out s (sndN d))) = sequent Γ B := by
  rw [mpTest,comparison,app₃,consequent,rhsValue,rhsValue,rightEval,leftEval,headEval]

theorem safeMP : Safe 2 mpTest := by
  intro m Δ D f x ih hit
  rw [mpPass] at hit
  rcases ih _ lessRight with no | ⟨k,Ξ,C,r,a,ea⟩
  · rw [no,combineReject] at hit
    exact False.elim (node_ne_nil _ _ hit.symm)
  have pos : x ≠ 0 := by
    intro z; rw [z,sndZero] at ea; exact positive ea.symm
  rw [r] at hit
  let l := out f (fstN x)
  have result : combine.eval (three (formula C) l (conclusion k (context Ξ) (formula C))) =
      sequent Δ D := by
    simp only [sequent,sndNode] at hit
    exact hit
  rw [combineValue] at result
  simp only [↓reduceIte] at result
  split at result
  rotate_left
  · exact False.elim (node_ne_nil _ _ result.symm)
  next majorEq =>
    obtain ⟨rfl,t⟩ := splitNode result
    have ce := Scan.contextUnique _ _ (splitNode t).1
    subst Ξ
    rw [(splitNode t).2] at majorEq
    obtain ⟨h,eh⟩ := child (Γ := Δ) (B := .imp C D) ih lessLeft majorEq
    have pairEq := fields x pos
    rw [eh,ea] at pairEq
    exact ⟨.impElim h a,congrArg (annotated Δ D 2) pairEq⟩

theorem emitMP (h : out s p = sequent Γ (.imp A B)) (a : out s q = sequent Γ A) :
    Pass mpTest s Γ B 2 (node p q) := by
  rw [mpPass,fstNode,sndNode,h,a]
  simp only [sequent,sndNode]
  exact hit _ _ _ _

end TimeTravelZF.Arithmetic.Certificate.Base