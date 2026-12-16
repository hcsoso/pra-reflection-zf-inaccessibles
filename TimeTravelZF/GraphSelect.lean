import TimeTravelZF.GraphRows

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

def chosen (f : Program 2) (g p : Term n) := Term.binary (Lists.selectBy f) g p
def passes (f : Program 2) (x p : Term n) := Formula.eq (.binary f x p) .one
def selectStep (f : Program 2) : Program 3 :=
  ifOne (f.apply₂ (.proj 0) (.proj 2)) (nodeCode.apply₂ (.proj 0) (.proj 1)) (.proj 1)

variable {f : Program 2}

def take (h : Proof Δ (passes f x a)) (g : Term n) :
    Proof Δ (.eq (chosen f (push x g) a) (push x (chosen f g a))) := by
  let ys := input x (chosen f g a) a
  have e : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  have arg := (binaryComp f (.proj 0) (.proj 2) ys e (.equation (.proj 2 ys))).eqTrans h
  exact (foldCons (.zero 1) (selectStep f) x g a).eqTrans (Orient.selectYes arg
    (binaryComp .nodeCode _ (.proj 1) ys e (.equation (.proj 1 ys))))

def skip (h : Proof Δ (passes f x a).neg) (g : Term n) :
    Proof Δ (.eq (chosen f (push x g) a) (chosen f g a)) := by
  let ys := input x (chosen f g a) a
  have arg := binaryComp (Δ := Δ) f (.proj 0) (.proj 2) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys))
  have bad : Proof Δ (Formula.eq (.app (f.apply₂ (.proj 0) (.proj 2)) ys) .one).neg :=
    .impIntro (.impElim (PRA.under _ h) ((PRA.under _ arg.symmEq).eqTrans assumeEq))
  exact (foldCons (.zero 1) (selectStep f) x g a).eqTrans
    (Orient.selectNo bad (.equation (.proj 1 ys)))

def selectTail (x : Term n) (h : Proof Δ (mem (chosen f g a) y)) :
    Proof Δ (mem (chosen f (push x g) a) y) := by
  refine Orient.split (passes f x a) ?_ ?_
  · exact changeMem (take assumeEq g) (memTail _ (PRA.under _ h))
  · exact changeMem (skip (.logical (.premise .zero)) g) (PRA.under _ h)

def selectLaw (f : Program 2) : Law where
  claim g p y := .imp (passes f y p) (.imp (mem g y) (mem (chosen f g p) y))
  free _ _ _ := .imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))
  subst := by intros; simp only [mem,passes,chosen,Formula.subst,Term.subst_binary,Term.subst_one]

def selectRules (f : Program 2) : (selectLaw f).Rules where
  nil _ y := .impIntro (.impIntro (.absurd (.impElim (nilFalse y) assumeEq)))
  cons := by
    intro m Γ x g p y ih
    let D := mem (push x g) y :: passes f y p :: Γ
    have yes : Proof D (passes f y p) := .logical (.premise (.succ .zero))
    have old := Proof.impElim (PRA.under (mem (push x g) y) (PRA.under (passes f y p) ih)) yes
    refine .impIntro (.impIntro (splitMem (x := x) (g := g) (a := y) assumeEq
      (.impIntro ?_) (.impIntro ?_)))
    · have eq : Proof (.eq x y :: D) (.eq x y) := assumeEq
      have hit : Proof (.eq x y :: D) (passes f x p) :=
        (mapTwo f eq (.refl _)).eqTrans (PRA.under _ yes)
      exact changeMem (take hit g)
        ((mapTwo Lists.member (.refl _) eq.symmEq).eqTrans (memHead _ _))
    · exact selectTail x (.impElim (PRA.under _ old) assumeEq)

def selected (h : Proof Δ (passes f y a)) (p : Proof Δ (mem g y)) :
    Proof Δ (mem (chosen f g a) y) :=
  .impElim (.impElim ((selectLaw f).prove (selectRules f) g a y) h) p

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
