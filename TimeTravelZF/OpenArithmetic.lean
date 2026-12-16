import TimeTravelZF.FrameProof

/-! Open equational deductions used by the table reader. The induction
variable is always slot zero. Older parameters are shifted before the
induction and restored by substitution. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)} {x y u v : Term n}

def mapOne (f : Program 1) (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (.unary f x) (.unary f y)) := by
  refine Proof.replaceArgs (f := f) (xs := Fin.cases x Fin.elim0)
    (ys := Fin.cases y Fin.elim0) (.refl _) ?_
  intro j
  refine Fin.cases ?_ (fun i => Fin.elim0 i) j
  exact h

def mapTwo (f : Program 2) (h : Proof Δ (.eq x y)) (g : Proof Δ (.eq u v)) :
    Proof Δ (.eq (.binary f x u) (.binary f y v)) := by
  refine Proof.replaceArgs (f := f) (xs := Fin.cases x (Fin.cases u Fin.elim0))
    (ys := Fin.cases y (Fin.cases v Fin.elim0)) (.refl _) ?_
  intro j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
  · exact h
  · exact g

def assumeEq {a b : Term n} : Proof (.eq a b :: Δ) (.eq a b) :=
  .logical (.premise .zero)

def rise (a : Term n) := a.rename Fin.succ

theorem dropRise (a b : Term n) :
    (rise a).subst (Fin.cases b Term.var) = a := by
  have e : (Fin.cases b Term.var : Fin (n+1) → Term n) ∘ Fin.succ = Term.var := by
    funext j; rfl
  rw [rise, Term.subst_rename, e, Term.subst_var]

theorem stepRise (a : Term n) :
    (rise a).subst (Fin.cases (.unary .succ (.var 0)) (fun i => .var i.succ)) = rise a := by
  have e : (Fin.cases (.unary .succ (.var 0)) (fun i => .var i.succ) :
      Fin (n+1) → Term (n+1)) ∘ Fin.succ = (fun i => Term.var i.succ) := by
    funext j; rfl
  rw [rise, Term.subst_rename, e]
  clear e
  induction a with
  | var => rfl
  | app f args ih =>
    simp only [Term.subst, Term.rename]
    exact congrArg (Term.app f) (funext ih)

def eqInd (a b : Term (n+1)) (t : Term n)
    (base : Proof Δ ((Formula.eq a b).instantiate .zero))
    (step : Proof (.eq a b :: Δ.map Formula.weaken) (atSuccessor (.eq a b))) :
    Proof Δ ((Formula.eq a b).instantiate t) :=
  .allElim t (.induction (.eq a b) (.eq a b) base (.impIntro step))

def predZero : Proof Δ (.eq (.unary .pred .zero) .zero) :=
  Proof.eqTrans (.equation (.recZero (.zero 0) (.proj 0) Fin.elim0))
    (.equation (.zero Fin.elim0))

def predSucc (a : Term n) : Proof Δ (.eq (.unary .pred (.unary .succ a)) a) :=
  Proof.eqTrans (.equation (.recSucc (.zero 0) (.proj 0) Fin.elim0 a))
    (.equation (.proj 0 _))

def walk (f : Program 1) : Program 2 := .recNat (.proj 0) (f.apply₁ (.proj 1))
def reversed (f : Program 1) : Program 2 := (walk f).apply₂ (.proj 1) (.proj 0)

def walkZero (f : Program 1) (a : Term n) :
    Proof Δ (.eq (.binary (walk f) .zero a) a) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact (recBase a (.proj 0) (f.apply₁ (.proj 1))).eqTrans
    (.equation (.proj 0 xs))

def walkSucc (f : Program 1) (i a : Term n) :
    Proof Δ (.eq (.binary (walk f) (.unary .succ i) a)
      (.unary f (.binary (walk f) i a))) := by
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases (.binary (walk f) i a) (Fin.cases a Fin.elim0))
  exact (recStep i a (.proj 0) (f.apply₁ (.proj 1))).eqTrans
    (unaryComp f (.proj 1) xs (.equation (.proj 1 xs)))

def reverseEq (f : Program 1) (a i : Term n) :
    Proof Δ (.eq (.binary (reversed f) a i) (.binary (walk f) i a)) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases i Fin.elim0)
  exact binaryComp _ _ _ xs (.equation (.proj 1 xs)) (.equation (.proj 0 xs))

def subZero (a : Term n) : Proof Δ (.eq (.binary .sub a .zero) a) :=
  (reverseEq .pred a .zero).eqTrans (walkZero _ _)

def subSucc (a i : Term n) : Proof Δ (.eq (.binary .sub a (.unary .succ i))
    (.unary .pred (.binary .sub a i))) :=
  (reverseEq .pred a _).eqTrans ((walkSucc .pred i a).eqTrans
    (mapOne .pred (reverseEq .pred a i).symmEq))

def addZero (a : Term n) : Proof Δ (.eq (.binary .add a .zero) a) :=
  (reverseEq .succ a .zero).eqTrans (walkZero _ _)

def addSucc (a i : Term n) : Proof Δ (.eq (.binary .add a (.unary .succ i))
    (.unary .succ (.binary .add a i))) :=
  (reverseEq .succ a _).eqTrans ((walkSucc .succ i a).eqTrans
    (mapOne .succ (reverseEq .succ a i).symmEq))

def zeroSub (i : Term n) : Proof Δ (.eq (.binary .sub .zero i) .zero) := by
  let a : Term (n+1) := .binary .sub .zero (.var 0)
  have h : Proof Δ ((Formula.eq a .zero).instantiate i) := by
    refine eqInd a .zero i ?_ ?_
    · simp only [a, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_zero,
        Term.subst, Fin.cases_zero]
      exact subZero _
    · simp only [atSuccessor, Formula.subst, a, Term.subst_binary, Term.subst_zero,
        Term.subst, Fin.cases_zero]
      exact (subSucc _ _).eqTrans ((mapOne .pred assumeEq).eqTrans predZero)
  simpa only [a, Formula.instantiate, Formula.subst, Term.subst_binary, Term.subst_zero,
    Term.subst, Fin.cases_zero] using h

end TimeTravelZF.Aux.Replay.Numeric.Internal
