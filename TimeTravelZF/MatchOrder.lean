import TimeTravelZF.AlignGuard

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


def pick (f a b : Term n) := Term.ternary .ifZero f a b
def toggle (f : Term n) := pick f .one .zero

variable {a b c e f x y i j : Term n}

def byFlag {R : Formula n} (f : Term n)
    (l : Proof (.eq f .zero :: Δ) R) (r : Proof (.eq f (.unary .succ (.unary .pred f)) :: Δ) R) :
    Proof Δ R := casesOf (P := .eq f .zero) (Q := .eq f (.unary .succ (.unary .pred f))) (zeroCases f) l r

def pickZero (h : Proof Δ (.eq f .zero)) (a b : Term n) : Proof Δ (.eq (pick f a b) a) :=
  (mapThree .ifZero h (.refl _) (.refl _)).eqTrans (zeroBranch _ _)

def pickSucc (h : Proof Δ (.eq f (.unary .succ i))) (a b : Term n) :
    Proof Δ (.eq (pick f a b) b) :=
  (mapThree .ifZero h (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def flip (f a b : Term n) : Proof Δ (.eq (pick (toggle f) a b) (pick f b a)) := by
  refine byFlag f ?_ ?_
  · have h : Proof (.eq f .zero :: Δ) (.eq f .zero) := assumeEq
    exact (pickSucc (pickZero h .one .zero) a b).eqTrans (pickZero h b a).symmEq
  · have h : Proof (.eq f (.unary .succ (.unary .pred f)) :: Δ)
        (.eq f (.unary .succ (.unary .pred f))) := assumeEq
    exact (pickZero (pickSucc h .one .zero) a b).eqTrans (pickSucc h b a).symmEq

def mapPick (p : Program 2) (f a b c e : Term n) :
    Proof Δ (.eq (pick f (.binary p a b) (.binary p c e))
      (.binary p (pick f a c) (pick f b e))) := by
  refine byFlag f ?_ ?_
  · have h : Proof (.eq f .zero :: Δ) (.eq f .zero) := assumeEq
    exact (pickZero h _ _).eqTrans (mapTwo p (pickZero h _ _) (pickZero h _ _)).symmEq
  · have h : Proof (.eq f (.unary .succ (.unary .pred f)) :: Δ)
        (.eq f (.unary .succ (.unary .pred f))) := assumeEq
    exact (pickSucc h _ _).eqTrans (mapTwo p (pickSucc h _ _) (pickSucc h _ _)).symmEq

def pickTag (j : Nat) (f a b : Term n) :
    Proof Δ (.eq (pick f (tagTerm j a) (tagTerm j b)) (tagTerm j (pick f a b))) :=
  (mapPick .nodeCode f (.numeral j) a (.numeral j) b).eqTrans
    (mapTwo .nodeCode (sameBranches _ _) (.refl _))

def pickJoin (j : Nat) (f a b c e : Term n) :
    Proof Δ (.eq (pick f (joinCode j a b) (joinCode j c e))
      (joinCode j (pick f a c) (pick f b e))) :=
  (pickTag j f _ _).eqTrans (mapTwo .nodeCode (.refl _) (mapPick .pairCode f a b c e))

def ordered (f : Term n) (h : Proof Δ (Compare.aligned i j x y)) :
    Proof Δ (Compare.aligned i j (pick f x y) (pick f y x)) := by
  refine byFlag f ?_ ?_
  · have z : Proof (.eq f .zero :: Δ) (.eq f .zero) := assumeEq
    exact Align.move (.refl _) (.refl _) (pickZero z x y).symmEq (pickZero z y x).symmEq (PRA.under _ h)
  · have z : Proof (.eq f (.unary .succ (.unary .pred f)) :: Δ)
        (.eq f (.unary .succ (.unary .pred f))) := assumeEq
    exact Align.move (.refl _) (.refl _) (pickSucc z x y).symmEq (pickSucc z y x).symmEq
      (PRA.under _ (Align.swap h))

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
