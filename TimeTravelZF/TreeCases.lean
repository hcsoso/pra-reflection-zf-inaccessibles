import TimeTravelZF.TreeOpen

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

/-- Alternative rules are tested for exact acceptance. A result greater
than one from the first program must still fall through. -/
def eitherP {k : Nat} (a b : Program k) :=
  ifZero.apply₃ (gate a (constNat k 1) (constNat k 1)) b (constNat k 1)

def choose (x y : Term n) := Term.ternary .ifZero (requireOne x .one) y .one

def eitherEq {k : Nat} (a b : Program k) (xs : Fin k → Term n) {x y : Term n}
    (ha : Proof Δ (.eq (.app a xs) x)) (hb : Proof Δ (.eq (.app b xs) y)) :
    Proof Δ (.eq (.app (eitherP a b) xs) (choose x y)) := by
  have o := oneEq (Δ := Δ) xs
  exact ternaryComp .ifZero _ _ _ xs
    (ternaryComp .ifZero _ _ (.zero k) xs (binaryComp .sub _ _ xs ha o)
      (ternaryComp .ifZero _ _ (.zero k) xs (binaryComp .sub _ _ xs o ha) o
        (.equation (.zero xs))) (.equation (.zero xs))) hb o

def firstChoice {x : Term n} (y : Term n) (ok : Proof Δ (.eq x .one)) :
    Proof Δ (.eq (choose x y) .one) :=
  (mapThree .ifZero (passOne (y := .one) ok) (.refl y) (.refl .one)).eqTrans (succBranch _ _ _)

def secondChoice (x : Term n) {y : Term n} (ok : Proof Δ (.eq y .one)) :
    Proof Δ (.eq (choose x y) .one) := by
  let z := requireOne x .one
  refine casesOf (P := .eq z .zero) (Q := .eq z (.unary .succ (.unary .pred z))) (zeroCases z) ?_ ?_
  · exact (mapThree .ifZero assumeEq (PRA.under _ ok) (.refl _)).eqTrans (zeroBranch _ _)
  · exact (mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def chooseCases {x y : Term n} {R : Formula n} (ok : Proof Δ (.eq (choose x y) .one))
    (first : Proof Δ (.imp (.eq x .one) R)) (second : Proof Δ (.imp (.eq y .one) R)) :
    Proof Δ R := by
  let z := requireOne x .one
  let P := Formula.eq z .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  refine casesOf (P := P) (Q := P.neg) split ?_ ?_
  · exact .impElim (PRA.under _ second)
      (((mapThree .ifZero (assumeEq : Proof (P :: Δ) P) (.refl y) (.refl .one)).eqTrans
        (zeroBranch _ _)).symmEq.eqTrans (PRA.under _ ok))
  · exact .impElim (PRA.under _ first) (needOne (y := .one) (.logical (.premise .zero)))

def branchValue (test rule : Program 3) (x : Term n) :=
  Term.ternary test x (.unary (scan rule) (lhs x)) (.unary (scan rule) (rhs x))

def branchEq (a b : Program 3) (x l r : Term n) :
    Proof Δ (.eq (.ternary (eitherP a b) x l r)
      (choose (.ternary a x l r) (.ternary b x l r))) :=
  eitherEq a b (Fin.cases x (Fin.cases l (Fin.cases r Fin.elim0))) (.refl _) (.refl _)

def branchCases {a b : Program 3} {x : Term n} {R : Formula n}
    (ok : Proof Δ (accepted (eitherP a b) x))
    (first : Proof Δ (.imp (.eq (branchValue a (eitherP a b) x) .one) R))
    (second : Proof Δ (.imp (.eq (branchValue b (eitherP a b) x) .one) R)) : Proof Δ R :=
  chooseCases ((branchEq a b x _ _).symmEq.eqTrans (openAccepted ok)) first second

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
