import TimeTravelZF.CertificateQuantify

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP
variable {n : Nat} {Γ : List (Formula n)} {A B : Formula n} {s : P} {d j : Nat}

def drop := Program.recNat (.proj 0 : Program 1) (rhs (.proj 1))
def pick (i x : Nat) := fstN (drop.eval (two i x))
def premiseTest := expect (lhs (drop.apply₂ data ctx)) goal

theorem pickZero (x : Nat) : pick 0 x = fstN x := rfl
theorem pickTail (i x : Nat) : pick (i+1) x = pick i (sndN x) := by
  have h : ∀ k, drop.eval (two (k+1) x) = drop.eval (two k (sndN x)) := by
    intro k
    have step (k z : Nat) : drop.eval (two (k+1) z) = sndN (drop.eval (two k z)) := by
      change (rhs (.proj 1 : Program 3)).eval (three k (drop.eval (two k z)) z) = _
      rw [rhsValue,project,second₃]
    induction k with
    | zero => rw [step]; rfl
    | succ k ih => rw [step,ih,step]
  exact congrArg fstN (h i)

theorem pickEmpty (i : Nat) : pick i 0 = 0 := by
  induction i with
  | zero => rw [pickZero,fstZero]
  | succ i ih => rw [pickTail,sndZero,ih]

theorem pickPosition (i : Position Γ B) : pick (position i) (context Γ) = formula B := by
  induction i with
  | zero => rw [position,context,pickZero,fstNode]
  | succ i ih => rw [position,context,pickTail,sndNode,ih]

theorem formPositive (A : Formula n) : formula A ≠ 0 := by
  cases A <;> rw [formula] <;> exact node_ne_nil _ _

theorem recoverPosition (Γ : List (Formula n)) (i : Nat) (e : pick i (context Γ) = formula B) :
    ∃ t : Position Γ B, i = position t := by
  induction Γ generalizing i with
  | nil =>
    rw [context,pickEmpty] at e
    exact False.elim (formPositive _ e.symm)
  | cons A Γ ih =>
    cases i with
    | zero =>
      rw [context,pickZero,fstNode] at e
      have u := formulaUnique _ _ e
      subst A
      exact ⟨.zero,rfl⟩
    | succ i =>
      rw [context,pickTail,sndNode] at e
      obtain ⟨u,rfl⟩ := ih i e
      exact ⟨.succ u,rfl⟩

theorem premisePass : Pass premiseTest s Γ B j d ↔ pick d (context Γ) = formula B := by
  rw [premiseTest,comparison,lhsValue,app₂,dataEval,ctxEval,goalEval]; rfl

theorem safePremise : Safe 0 premiseTest := by
  intro m Δ D f x _ hit
  obtain ⟨i,rfl⟩ := recoverPosition Δ x (premisePass.mp hit)
  exact ⟨.logical (.premise i),rfl⟩

def leafTest (expr : P) := both (expect data (.zero 2)) (expect goal expr)
def peirceTest :=
  let a := second goal
  let b := second (first (first goal))
  leafTest (binary 3 (binary 3 (binary 3 a b) a) a)
def reflTest := leafTest (binary 1 (first goal) (first goal))

theorem leafPass (expr : P) : Pass (leafTest expr) s Γ B j d ↔
    d = 0 ∧ formula B = expr.eval (ρ s Γ B j d) := by
  rw [leafTest,bothPass,comparison,comparison,dataEval,Symbol.zeroEval,goalEval]

theorem binaryValue (i : Nat) (x y : P) (r : Fin 2 → Nat) :
    (binary i x y).eval r = node i (node (x.eval r) (y.eval r)) := by
  rw [binary,tagValue,stackValue]

theorem implicationShape (F : Formula n) {x y : Nat} (h : formula F = node 3 (node x y)) :
    ∃ C D : Formula n, F = .imp C D ∧ x = formula C ∧ y = formula D := by
  cases F <;> rw [formula] at h <;> try (have := (splitNode h).1; contradiction)
  have u := splitNode (splitNode h).2
  exact ⟨_,_,rfl,u.1.symm,u.2.symm⟩

theorem equalityShape (F : Formula n) {x y : Nat} (h : formula F = node 1 (node x y)) :
    ∃ t u : Term n, F = .eq t u ∧ x = term t ∧ y = term u := by
  cases F <;> rw [formula] at h <;> try (have := (splitNode h).1; contradiction)
  have u := splitNode (splitNode h).2
  exact ⟨_,_,rfl,u.1.symm,u.2.symm⟩

theorem peirceShape (F : Formula n) {x y : Nat}
    (h : formula F = node 3 (node (node 3 (node (node 3 (node x y)) x)) x)) :
    ∃ C D : Formula n, F = .imp (.imp (.imp C D) C) C := by
  obtain ⟨U,C,rfl,h₁,hc⟩ := implicationShape F h
  obtain ⟨V,C',rfl,h₂,hc'⟩ := implicationShape U h₁.symm
  obtain ⟨C'',D,rfl,hc'',_⟩ := implicationShape V h₂.symm
  rw [formulaUnique _ _ (hc''.symm.trans hc),formulaUnique _ _ (hc'.symm.trans hc)]
  exact ⟨C,D,rfl⟩

theorem safePeirce : Safe 10 peirceTest := by
  intro m Δ D f x _ hit
  unfold peirceTest at hit
  obtain ⟨rfl,e⟩ := (leafPass _).mp hit
  simp only [binaryValue] at e
  obtain ⟨C,H,rfl⟩ := peirceShape D e
  exact ⟨.peirce,rfl⟩

theorem safeRefl : Safe 13 reflTest := by
  intro m Δ D f x _ hit
  obtain ⟨rfl,e⟩ := (leafPass _).mp hit
  rw [binaryValue] at e
  obtain ⟨t,u,rfl,l,r⟩ := equalityShape D e
  have eq := termUnique _ _ (l.symm.trans r)
  subst u
  exact ⟨.refl t,rfl⟩

theorem emitPeirce : Pass peirceTest s Γ (.imp (.imp (.imp A B) A) A) 10 0 := by
  simp only [peirceTest,leafPass,binaryValue,first,second,lhsValue,rhsValue,goalEval,
    formula,fstNode,sndNode,and_self]
theorem emitRefl (t : Term n) : Pass reflTest s Γ (.eq t t) 13 0 := by
  simp only [reflTest,leafPass,binaryValue,first,lhsValue,rhsValue,goalEval,
    formula,fstNode,sndNode,and_self]

end TimeTravelZF.Arithmetic.Certificate.Base