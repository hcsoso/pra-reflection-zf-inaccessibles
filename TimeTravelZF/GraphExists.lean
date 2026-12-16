import TimeTravelZF.RoofContinue

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Grid
open Script.Scan
variable {x y i j k g h a b c d t u v : Term n}

variable {f : Program 2}
def anyStep (f : Program 2) : Program 3 := orP (f.apply₂ (.proj 0) (.proj 2)) (.proj 1)

def anyHead (h : Proof Δ (passes f x a)) (g : Term n) :
    Proof Δ (passes (Lists.existsIn f) (push x g) a) := by
  let ys := input x (.binary (Lists.existsIn f) g a) a
  have test := (binaryComp f (.proj 0) (.proj 2) ys
    (.equation (.proj 0 ys)) (.equation (.proj 2 ys))).eqTrans h
  exact (foldCons (.zero 1) (anyStep f) x g a).eqTrans (Orient.selectYes test (oneEq ys))

def anyTail (x : Term n) (h : Proof Δ (passes (Lists.existsIn f) g a)) :
    Proof Δ (passes (Lists.existsIn f) (push x g) a) := by
  let ys := input x (.binary (Lists.existsIn f) g a) a
  let q := f.apply₂ (Program.proj (n := 3) 0) (.proj 2)
  refine (foldCons (.zero 1) (anyStep f) x g a).eqTrans ?_
  refine Orient.split (.eq (.app q ys) .one) ?_ ?_
  · exact Orient.selectYes assumeEq (oneEq ys)
  · exact Orient.selectNo (.logical (.premise .zero))
      ((Proof.equation (.proj 1 ys)).eqTrans (PRA.under _ h))

def anyLaw (f : Program 2) : Law where
  claim g p y := .imp (passes f y p) (.imp (mem g y) (passes (Lists.existsIn f) g p))
  free _ _ _ := .imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))
  subst := by intros; simp only [mem,passes,Formula.subst,Term.subst_binary,Term.subst_one]

def anyRules (f : Program 2) : (anyLaw f).Rules where
  nil _ y := .impIntro (.impIntro (.absurd (.impElim (nilFalse y) assumeEq)))
  cons := by
    intro m Γ x g p y ih
    let D := mem (push x g) y :: passes f y p :: Γ
    have yes : Proof D (passes f y p) := .logical (.premise (.succ .zero))
    have old := Proof.impElim (PRA.under (mem (push x g) y) (PRA.under (passes f y p) ih)) yes
    refine .impIntro (.impIntro (splitMem (x := x) (g := g) (a := y) assumeEq
      (.impIntro ?_) (.impIntro ?_)))
    · exact anyHead ((mapTwo f assumeEq (.refl p)).eqTrans (PRA.under _ yes)) g
    · exact anyTail x (.impElim (PRA.under _ old) assumeEq)

def anyOf (h : Proof Δ (passes f y a)) (p : Proof Δ (mem g y)) :
    Proof Δ (passes (Lists.existsIn f) g a) :=
  .impElim (.impElim ((anyLaw f).prove (anyRules f) g a y) h) p

end TreeScan.Travel.Grid

end TimeTravelZF.Aux.Replay.Numeric.Internal
