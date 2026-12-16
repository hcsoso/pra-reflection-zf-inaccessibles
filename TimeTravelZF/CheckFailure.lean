import TimeTravelZF.DenyNested

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

/-- Zero means every tested index passed. A positive result records the
last failing index plus one, so index zero is distinguishable from success. -/
def step (q : Program 2) : Program 3 :=
  ifOne (q.apply₂ (.proj 0) (.proj 2)) (.proj 1) (succ.apply₁ (.proj 0))

def check (q : Program 2) := Program.recNat (.zero 1) (step q)
def bad (q : Program 2) (k x : Term n) := Term.binary (check q) k x
def passes (q : Program 2) (k x : Term n) := Formula.eq (bad q k x) .zero
def ok (q : Program 2) (i x : Term n) := Formula.eq (.binary q i x) .one

variable {q : Program 2}

def empty (q : Program 2) (x : Term n) : Proof Δ (passes q .zero x) := nilBase x _

def yes (h : Proof Δ (ok q i x)) :
    Proof Δ (.eq (bad q (.unary .succ i) x) (bad q i x)) := by
  let ys := input i (bad q i x) x
  have a := binaryComp (Δ := Δ) q (.proj 0) (.proj 2) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys))
  exact (recStep i x (.zero 1) (step q)).eqTrans
    (Orient.selectYes (a.eqTrans h) (.equation (.proj 1 ys)))

def no (h : Proof Δ (ok q i x).neg) :
    Proof Δ (.eq (bad q (.unary .succ i) x) (.unary .succ i)) := by
  let ys := input i (bad q i x) x
  have a := binaryComp (Δ := Δ) q (.proj 0) (.proj 2) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys))
  have e : Proof Δ (Formula.eq (.app (q.apply₂ (.proj 0) (.proj 2)) ys) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) ((PRA.under _ a.symmEq).eqTrans assumeEq))
  exact (recStep i x (.zero 1) (step q)).eqTrans
    (Orient.selectNo e (unaryComp .succ (.proj 0) ys (.equation (.proj 0 ys))))

def lastTest (h : Proof Δ (passes q (.unary .succ i) x)) : Proof Δ (ok q i x) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
  have fail := no (q := q) (i := i) (x := x) (Δ := (ok q i x).neg :: Δ) (.logical (.premise .zero))
  exact .impElim (.succNotZero i) (fail.symmEq.eqTrans (PRA.under _ h))

def previous (h : Proof Δ (passes q (.unary .succ i) x)) : Proof Δ (passes q i x) :=
  (yes (lastTest h)).symmEq.eqTrans h

def shorter (q : Program 2) (i x d : Term n) :=
  Formula.imp (passes q (plus i d) x) (passes q i x)

def monotone (q : Program 2) (i x d : Term n) : Proof Δ (shorter q i x d) := by
  let A := shorter q (rise i) (rise x) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,shorter,passes,bad,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((mapTwo (check q) (addZero i).symmEq (.refl x)).eqTrans assumeEq)
    · simp only [A,shorter,passes,bad,plus,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero)))
        (previous (q := q) (i := plus (rise i) (.var 0)) (x := rise x)
          ((mapTwo (check q) (addSucc _ _).symmEq (.refl _)).eqTrans assumeEq))))
  simpa only [A,shorter,passes,bad,plus,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim d h

def read (h : Proof Δ (passes q k x)) (lt : Proof Δ (Internal.lower k (.unary .succ i))) :
    Proof Δ (ok q i x) :=
  lastTest (.impElim (monotone q (.unary .succ i) x (.binary .sub k (.unary .succ i)))
    ((mapTwo (check q) lt (.refl x)).eqTrans h))

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
