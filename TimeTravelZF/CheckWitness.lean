import TimeTravelZF.CheckFailure

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

variable {q : Program 2}

def witness (q : Program 2) (k x : Term n) := Term.unary .pred (bad q k x)
def detects (q : Program 2) (k x : Term n) :=
  Formula.imp (passes q k x).neg
    (.conj (Internal.lower k (.unary .succ (witness q k x))) (ok q (witness q k x) x).neg)

def failedAt {v : Term n} (e : Proof Δ (.eq (witness q k x) v))
    (lt : Proof Δ (Internal.lower k (.unary .succ v))) (fail : Proof Δ (ok q v x).neg) :
    Proof Δ (.conj (Internal.lower k (.unary .succ (witness q k x))) (ok q (witness q k x) x).neg) :=
  .conjIntro (replaceBound (.refl _) (mapOne .succ e.symmEq) lt)
    (.impIntro (.impElim (PRA.under _ fail)
      ((mapTwo q (PRA.under _ e.symmEq) (.refl _)).eqTrans assumeEq)))

def next (q : Program 2) (k x : Term n) :
    Proof Δ (.imp (detects q k x) (detects q (.unary .succ k) x)) := by
  refine .impIntro (.impIntro (Orient.split (ok q k x) ?_ ?_))
  · let Γ := ok q k x :: (passes q (.unary .succ k) x).neg :: detects q k x :: Δ
    have e := yes (q := q) (i := k) (x := x) (Δ := Γ) assumeEq
    have fail : Proof Γ (passes q k x).neg :=
      .impIntro (.impElim (.logical (.premise (.succ (.succ .zero))))
        ((PRA.under _ e).eqTrans assumeEq))
    have old : Proof Γ (detects q k x) := .logical (.premise (.succ (.succ .zero)))
    have h := Proof.impElim old fail
    exact failedAt (mapOne .pred e) (withinNext (.conjLeft h)) (.conjRight h)
  · have fail : Proof ((ok q k x).neg :: (passes q (.unary .succ k) x).neg :: detects q k x :: Δ)
        (ok q k x).neg := .logical (.premise .zero)
    exact failedAt ((mapOne .pred (no fail)).eqTrans (predSucc k)) (withinSelf _) fail

def detect (q : Program 2) (k x : Term n) : Proof Δ (detects q k x) := by
  let A := detects q (.var 0) (rise x)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.imp (.eq _ _) .falsum)
      (.conj (.eq _ _) (.imp (.eq _ _) .falsum))) ?_ ?_
    · simp only [A,detects,passes,bad,witness,ok,Internal.lower,Formula.neg,Formula.instantiate,
        Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
        dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.absurd (.impElim (.logical (.premise .zero)) (empty q x)))
    · simp only [A,detects,passes,bad,witness,ok,Internal.lower,Formula.neg,atSuccessor,
        Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
        stepRise,Term.subst,Fin.cases_zero]
      exact next q _ _
  simpa only [A,detects,passes,bad,witness,ok,Internal.lower,Formula.neg,Formula.instantiate,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
    dropRise,Term.subst,Fin.cases_zero] using Proof.allElim k h

def certify (h : Proof Δ (.imp (Internal.lower k (.unary .succ (witness q k x)))
    (ok q (witness q k x) x))) : Proof Δ (passes q k x) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro ?_)
  have bad := Proof.impElim (detect (Δ := (passes q k x).neg :: Δ) q k x) (.logical (.premise .zero))
  exact .absurd (.impElim (.conjRight bad) (.impElim (PRA.under _ h) (.conjLeft bad)))

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
