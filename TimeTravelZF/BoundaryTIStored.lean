import TimeTravelZF.BoundaryTILocal
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Stored
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan TreeScan.Travel
variable {n m : Nat} {Δ : List (Formula n)} {x y g h : Term n} {P : Formula 1}

/-- Each row is checked independently. The check can be an arbitrary
arithmetic formula, even when no primitive recursive truth test exists. -/
def check (P : Formula 1) (x : Term n) := P.subst (fun _ => x)
def valid (P : Formula 1) (g : Term n) :=
  Formula.all (.imp (mem (rise g) (.var 0)) (check P (.var 0)))

theorem substCheck (P : Formula 1) (x : Term n) (σ : Fin n → Term m) :
    (check P x).subst σ = check P (x.subst σ) := formulaComp _ _ _

theorem substValid (P : Formula 1) (g : Term n) (σ : Fin n → Term m) :
    (valid P g).subst σ = valid P (g.subst σ) := by
  unfold valid
  change Formula.all ((Formula.imp _ (check P _)).subst (lift σ)) = _
  rw [Formula.subst,substCheck]
  simp only [mem,Formula.subst,Term.subst_binary,Term.subst_one,rise,Term.subst_rename,
    renameAfter,Term.subst]
  rfl

theorem wkCheck (P : Formula 1) (x : Term n) :
    (check P x).weaken = check P (rise x) := by
  rw [Formula.weaken,← Formula.subst_var ((check P x).rename _),Formula.subst_rename,
    substCheck,← Term.subst_rename,Term.subst_var]
  rfl

theorem wkValid (P : Formula 1) (g : Term n) :
    (valid P g).weaken = valid P (rise g) := by
  rw [Formula.weaken,← Formula.subst_var ((valid P g).rename _),Formula.subst_rename,
    substValid,← Term.subst_rename,Term.subst_var]
  rfl

def move (e : Proof Δ (.eq x y)) (d : Proof Δ (check P x)) : Proof Δ (check P y) := by
  have openAt (t : Term n) : (check P (.var 0)).instantiate t = check P t := by
    rw [Formula.instantiate,substCheck]; rfl
  rw [← openAt x] at d
  rw [← openAt y]
  exact .replace _ e d

def get (v : Proof Δ (valid P g)) (hit : Proof Δ (mem g x)) : Proof Δ (check P x) := by
  have d := Proof.allElim x v
  change Proof Δ ((Formula.imp _ (check P _)).instantiate x) at d
  rw [Formula.instantiate,Formula.subst,substCheck] at d
  simp only [mem,Formula.subst,Term.subst_binary,Term.subst_one,dropRise,
    Term.subst,Fin.cases_zero] at d
  exact .impElim d hit

def empty (P : Formula 1) : Proof Δ (valid P .zero) := by
  unfold valid rise
  rw [Term.rename_zero]
  exact .allIntro (.impIntro (.absurd (.impElim (Grid.nilFalse (.var 0)) (.logical (.premise .zero)))))

def save (row : Proof Δ (check P x)) (old : Proof Δ (valid P g)) :
    Proof Δ (valid P (push x g)) := by
  let E := mem (push (rise x) (rise g)) (.var 0)
  have transfer : Proof Δ (.imp (check P x) (.imp (valid P g) (valid P (push x g)))) := by
    refine .impIntro (.impIntro ?_)
    unfold valid
    rw [show rise (push x g) = push (rise x) (rise g) by simp only [rise,push,Term.rename_binary]]
    refine .allIntro (.impIntro ?_)
    let Ξ := E :: (valid P g :: check P x :: Δ).map Formula.weaken
    have a : Proof Ξ (check P x).weaken := .logical (.premise (.succ (.succ .zero)))
    have b : Proof Ξ (valid P g).weaken := .logical (.premise (.succ .zero))
    rw [wkCheck] at a
    rw [wkValid] at b
    have hit : Proof Ξ E := assumeEq
    exact Grid.splitMem (x := rise x) (g := rise g) (a := .var 0) hit (.impIntro (move assumeEq (PRA.under _ a)))
      (.impIntro (get (PRA.under _ b) assumeEq))
  exact .impElim (.impElim transfer row) old

end TimeTravelZF.Inaccessible.Induction.Stored
