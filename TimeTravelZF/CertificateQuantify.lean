import TimeTravelZF.CertificateConjunction

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP
variable {n : Nat} {Γ : List (Formula n)} {A : Formula (n+1)} {B : Formula n}
  {s : P} {p q d j : Nat}

def fresh := succ.apply₁ width
def outer := Shift.liftContext.apply₁ ctx
def shifted := Shift.form.apply₂ goal (.zero 2)
def allTest := both (expect (lhs goal) (constNat 2 4))
  (expect single (line fresh outer (rhs goal)))
def body := rhs (consequent left)
def caseTest := both (expect left (here (tagNode 5 body)))
  (expect right (line fresh (stack body outer) shifted))

theorem freshValue : fresh.eval (ρ s Γ B j d) = n+1 := by rw [fresh,Symbol.succEval,widthEval]
theorem outerValue : outer.eval (ρ s Γ B j d) = context (Γ.map Formula.weaken) := by
  rw [outer,app₁,ctxEval,Shift.mapContext]
theorem shiftValue : shifted.eval (ρ s Γ B j d) = formula B.weaken := by
  rw [shifted,app₂,goalEval,Symbol.zeroEval]
  exact (Shift.mapFormula B 0).trans (by rw [Shift.zeroInsert]; rfl)

theorem allPass : Pass allTest s Γ B j d ↔ fstN (formula B) = 4 ∧
    out s d = conclusion (n+1) (context (Γ.map Formula.weaken)) (sndN (formula B)) := by
  simp only [allTest,bothPass,comparison,lhsValue,rhsValue,goalEval,eval_constNat,
    singleEval,lineValue,freshValue,outerValue]

theorem allForm (C : Formula n) (h : fstN (formula C) = 4) :
    ∃ E : Formula (n+1), C = .all E := by
  cases C <;> simp only [formula,fstNode] at h <;> try contradiction
  exact ⟨_,rfl⟩

theorem safeAll : Safe 5 allTest := by
  intro m Δ D f x ih hit
  obtain ⟨tag,u⟩ := allPass.mp hit
  obtain ⟨C,rfl⟩ := allForm D tag
  rw [formula,sndNode] at u
  obtain ⟨d,e⟩ := child (Γ := Δ.map Formula.weaken) (B := C) ih lessData u
  exact ⟨.allIntro d,congrArg (annotated Δ (.all C) 5) e⟩

theorem emitAll (h : out s p = sequent (Γ.map Formula.weaken) A) :
    Pass allTest s Γ (.all A) 5 p := by
  rw [allPass,formula,fstNode,sndNode]
  exact ⟨rfl,h⟩

def source (z : Nat) := sndN (sndN (sndN z))

theorem casePass : Pass caseTest s Γ B j d ↔
    out s (fstN d) = conclusion n (context Γ) (node 5 (source (out s (fstN d)))) ∧
    out s (sndN d) = conclusion (n+1)
      (node (source (out s (fstN d))) (context (Γ.map Formula.weaken))) (formula B.weaken) := by
  simp only [caseTest,bothPass,comparison,hereValue,tagValue,stackValue,lineValue,
    freshValue,outerValue,shiftValue,body,consequent,rhsValue,leftEval,rightEval,source]

theorem exChild {z : Nat} (ih : Before s (annotated Γ B j d))
    (h : out s (fstN d) = conclusion n (context Γ) (node 5 z)) :
    ∃ C : Formula (n+1), z = formula C ∧ Derives (fstN d) Γ (.ex C) := by
  rcases ih _ lessLeft with fail | ⟨k,Ξ,H,r,t⟩
  · exact False.elim (node_ne_nil _ _ (h.symm.trans fail))
  obtain ⟨rfl,u⟩ := splitNode (h.symm.trans r)
  have ce := Scan.contextUnique _ _ (splitNode u).1
  subst Ξ
  have e := (splitNode u).2
  cases H <;> rw [formula] at e <;> try (have := (splitNode e).1; contradiction)
  exact ⟨_,(splitNode e).2,t⟩

theorem safeCase : Safe 7 caseTest := by
  intro m Δ D f x ih hit
  obtain ⟨l,r⟩ := casePass.mp hit
  obtain ⟨C,u,d,ed⟩ := exChild ih l
  rw [u] at r
  obtain ⟨g,eg⟩ := child (Γ := C :: Δ.map Formula.weaken) (B := D.weaken) ih lessRight r
  have nz : x ≠ 0 := by intro z; rw [z,fstZero] at ed; exact positive ed.symm
  have eq := fields x nz
  rw [ed,eg] at eq
  exact ⟨.exElim d g,congrArg (annotated Δ D 7) eq⟩

theorem emitCase (l : out s p = sequent Γ (.ex A))
    (r : out s q = sequent (A :: Γ.map Formula.weaken) B.weaken) :
    Pass caseTest s Γ B 7 (node p q) := by
  rw [casePass,fstNode,sndNode,l,r]
  simp only [source,sequent,formula,sndNode,context,conclusion,and_self]

end TimeTravelZF.Arithmetic.Certificate.Base