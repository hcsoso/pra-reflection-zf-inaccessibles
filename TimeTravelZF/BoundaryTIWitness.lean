import TimeTravelZF.BoundaryTICallback
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Witness
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {xs : List (Term n)}
  {x y z a b : Term n} {A B : Signed.Formula}

/-- A single number supplies the numerical choices down both sides
of each conjunction. Negative leaves defer their arguments to a call. -/
def supports (xs : List (Term n)) (z : Term n) : Signed.Formula → Formula n
  | .atom d => NumberTerms.atom xs d
  | .neg A => (NumberTerms.formula xs A).neg
  | .conj A B => .conj (supports xs (fst z) A) (supports xs (snd z) B)
  | .ex A => supports (fst z :: xs) (snd z) A

def available (xs : List (Term n)) (A : Signed.Formula) :=
  Formula.ex (supports (xs.map rise) (.var 0) A)

theorem substSupports (xs : List (Term n)) (z : Term n) (A : Signed.Formula) (σ : Fin n → Term m) :
    (supports xs z A).subst σ = supports (xs.map (Term.subst σ)) (z.subst σ) A := by
  induction A generalizing xs z with
  | atom d => exact Answers.substAtom σ xs d
  | neg A => exact congrArg Formula.neg (Answers.substFormula σ xs A)
  | conj A B ih jh | ex A ih =>
    simp only [supports,Formula.subst, *,fst,snd,Term.subst_unary,List.map_cons]

theorem lifted (xs : List (Term n)) (A : Signed.Formula) :
    (available xs A).weaken = available (xs.map rise) A := by
  unfold available Formula.weaken
  rw [Formula.rename,← Formula.subst_var ((supports _ _ _).rename _),Formula.subst_rename,substSupports]
  simp only [List.map_map,Function.comp_def,rise,Term.subst_rename,Term.subst,Function.comp_apply]
  congr 2
  apply List.map_congr_left
  intro t _
  rw [← Term.subst_var ((t.rename Fin.succ).rename Fin.succ),Term.subst_rename,Term.subst_rename]
  rfl

theorem opened (xs : List (Term n)) (x : Term n) (A : Signed.Formula) :
    (supports (xs.map rise) (.var 0) A).instantiate x = supports xs x A := by
  simp only [Formula.instantiate,substSupports,List.map_map,Function.comp_def,dropRise,
    Term.subst,Fin.cases_zero]
  simp

def pack (h : Proof Δ (supports xs x A)) : Proof Δ (available xs A) := by
  refine .exIntro x ?_
  rw [opened]
  exact h

def move (e : Proof Δ (.eq x y)) (h : Proof Δ (supports xs x A)) :
    Proof Δ (supports xs y A) := by
  rw [← opened xs x] at h
  rw [← opened xs y]
  exact .replace _ e h

def head (e : Proof Δ (.eq x y)) (h : Proof Δ (supports (x :: xs) z A)) :
    Proof Δ (supports (y :: xs) z A) := by
  have eq (u : Term n) :
      (supports (.var 0 :: xs.map rise) (rise z) A).instantiate u = supports (u :: xs) z A := by
    simp only [Formula.instantiate,substSupports,List.map_cons,List.map_map,Function.comp_def,
      dropRise,Term.subst,Fin.cases_zero]
    simp
  rw [← eq x] at h
  rw [← eq y]
  exact .replace _ e h

def both (l : Proof Δ (supports xs x A)) (r : Proof Δ (supports xs y B)) :
    Proof Δ (supports xs (pair x y) (.conj A B)) :=
  .conjIntro (move (pairFields.left x y).symmEq l) (move (pairFields.right x y).symmEq r)

def bind (h : Proof Δ (supports (x :: xs) y A)) :
    Proof Δ (supports xs (pair x y) (.ex A)) :=
  move (A := A) (xs := fst (pair x y) :: xs) (pairFields.right x y).symmEq (head (pairFields.left x y).symmEq h)

end TimeTravelZF.Inaccessible.Induction.Witness
