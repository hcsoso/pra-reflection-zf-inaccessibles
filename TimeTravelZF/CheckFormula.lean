import TimeTravelZF.CheckCompile

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

namespace Test
variable {m : Nat} {σ : Fin m → Term n} {q r : Program m} {A B : Formula n}

def implies (a : Reflects σ q A) (b : Reflects σ r B) :
    Reflects σ (ifOne q r (constNat m 1)) (.imp A B) where
  give := by
    intro Γ h
    refine Orient.split (.eq (.app q σ) .one) ?_ ?_
    · exact Orient.selectYes assumeEq (b.give (.impElim (PRA.under _ h) (a.take assumeEq)))
    · exact Orient.selectNo (.logical (.premise .zero)) (oneEq σ)
  take := by
    intro Γ h
    refine .impIntro (b.take ?_)
    have e := a.give (Γ := A :: Γ) (.logical (.premise .zero))
    exact (Orient.selectYes (u := r) (v := constNat m 1) e (.refl _)).symmEq.eqTrans (PRA.under _ h)

def bottom (σ : Fin m → Term n) : Reflects σ (constNat m 0) .falsum where
  give h := .absurd h
  take h := .impElim (.succNotZero .zero) (h.symmEq.eqTrans (numeralEquation σ 0))

def verify (σ : Fin m → Term n) (A : Formula m) (h : plain A) :
    Reflects σ (code A) (A.subst σ) := by
  match A with
  | .falsum => exact bottom σ
  | .eq a b => exact equality σ a b
  | .conj a b => exact both (verify σ a h.1) (verify σ b h.2)
  | .imp a b => exact implies (verify σ a h.1) (verify σ b h.2)
  | .all _ => exact False.elim h
  | .ex _ => exact False.elim h

def correct (σ : Fin m → Term n) {A : Formula m} (h : QuantifierFree A) :
    Reflects σ (code A) (A.subst σ) := verify σ A (plainOf h)

end Test

def args (s f x t : Term n) : Fin 2 → Term n :=
  Fin.cases (pair f (pair x t)) (Fin.cases s Fin.elim0)

def verifyAt {A : Formula 2} (free : QuantifierFree A)
    (h : Proof Δ (aligned (Test.code A) s g xs a)) (hit : Proof Δ (mem g f)) :
    Proof Δ (A.subst (args s f (pick g xs f) (pick g a f))) :=
  (Test.correct _ free).take (.conjRight (.conjRight (select h hit)))

def addRow {A : Formula 2} (free : QuantifierFree A)
    (h : Proof Δ (aligned (Test.code A) s g xs a))
    (new : Proof Δ (A.subst (args s f x t))) :
    Proof Δ (aligned (Test.code A) s (push f g) (push x xs) (push t a)) :=
  extend h ((Test.correct _ free).give new)

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
