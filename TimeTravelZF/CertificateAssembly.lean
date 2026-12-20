import TimeTravelZF.CertificateExact

/-! Local proof assembly in PRA. The scope program checks the two contexts
at the parent width. No arithmetic induction on formulas occurs here. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Scan.Rules
open PRLogic PRA Program Stopping MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {w g h a p x : Term n} (R : Rules)

def nextCode (g p : Term n) := cons (.numeral 5) (cons g p)
def ok (p w g a : Term n) := Formula.eq (read R.scanner p) (seq w g a)

def generalEq (hit : Proof Δ (.eq (.ternary R.scope w g h) .one)) :
    Proof Δ (.eq (.binary R.general g (seq (.unary .succ w) h a)) (seq w g (bind a))) := by
  let xs := slots g (seq (.unary .succ w) h a)
  have i : Proof Δ (.eq (.app parent xs) g) := .equation (.proj 0 xs)
  have j : Proof Δ (.eq (.app subproof xs) (seq (.unary .succ w) h a)) := .equation (.proj 1 xs)
  have prev := (unaryComp .pred _ xs (left j)).eqTrans (predSucc w)
  have valid : Proof Δ (.eq (.app (R.scope.apply₃ width parent lifted) xs) .one) :=
    (ternaryComp R.scope _ _ _ xs prev i (left (right j))).eqTrans hit
  have result : Proof Δ (.eq (.app bindResult xs) (seq w g (bind a))) :=
    binaryComp .nodeCode _ _ xs prev (binaryComp .nodeCode _ _ xs i
      (binaryComp .nodeCode _ _ xs (constantAt 4 xs) (right (right j))))
  exact takeSucc (lhs subproof) (.zero 2) _ xs (left j)
    (matched valid (constantAt 1 xs) result)

def row (i : Nat) (x : Term n) := slots (cons (.numeral i) x)
  (.unary (table (step R.scanner)) (cons (.numeral i) x))

def ordinary {i : Nat} (e₄ : i ≠ 4) (e₂ : i ≠ 2) (e₃ : i ≠ 3)
    (d : Proof Δ (.eq (.app R.leaves (R.row i x)) a)) :
    Proof Δ (.eq (read R.scanner (cons (.numeral i) x)) a) := by
  let z := cons (.numeral i) x
  let f := step R.scanner
  let t := Term.unary (table f) z
  let xs := R.row i x
  have no (j : Nat) (e : i ≠ j) : Proof Δ (.eq (.app (tagTest j) xs) .zero) := by
    have v := tagEq (Δ := Δ) i j x t
    simp only [e,↓reduceIte] at v
    exact v
  refine (Unary.courseEq f z).eqTrans (takeZero tag R.scanner _ xs (no _ e₄) ?_)
  refine takeZero (tagTest 2) (dispatch R.last) _ xs (no _ e₂) ?_
  refine takeZero (tagTest 3) R.last _ xs (no _ e₃) ?_
  have key : Proof Δ (.eq (.app (.proj 0) xs) z) := .equation (.proj 0 xs)
  exact takeSucc (.proj 0) (.zero 2) R.leaves xs (key.eqTrans (nodeEq _ _)) d

def generalize (hit : Proof Δ (.eq (.ternary R.scope w g h) .one))
    (old : Proof Δ (R.ok p (.unary .succ w) h a)) :
    Proof Δ (R.ok (nextCode g p) w g (bind a)) := by
  let z := nextCode g p
  let f := step R.scanner
  let t := Term.unary (table f) z
  let xs := R.row 5 (cons g p)
  have i : Proof Δ (.eq (.app (.proj 0) xs) z) := .equation (.proj 0 xs)
  have j : Proof Δ (.eq (.app (.proj 1) xs) t) := .equation (.proj 1 xs)
  have data : Proof Δ (.eq (.app payload xs) (cons g p)) := right i
  have readAt := (ternaryComp .readTable _ _ _ xs i j (right data)).eqTrans
    ((TreeScan.readBelow f (descend (nodeRightGap _ _) (nodeRightGap _ _))).eqTrans old)
  have ans := (binaryComp R.general _ _ xs (left data) readAt).eqTrans (R.generalEq hit)
  refine R.ordinary (i := 5) (x := cons g p) (by decide) (by decide) (by decide) ?_
  unfold leaves choose
  refine takeZero (tagTest 0) _ _ xs (tagEq 5 0 _ t) ?_
  refine takeZero (tagTest 1) _ _ xs (tagEq 5 1 _ t) ?_
  exact takeSucc (tagTest 5) (.zero 2) R.runGeneral xs (tagEq 5 5 _ t) ans

def leaf (checked : Proof Δ (.eq (.unary R.base x) (seq w g a))) :
    Proof Δ (R.ok (cons (.numeral 0) x) w g a) := by
  let xs := R.row 0 x
  let t := Term.unary (table (step R.scanner)) (cons (.numeral 0) x)
  have key : Proof Δ (.eq (.app (.proj 0) xs) (cons (.numeral 0) x)) := .equation (.proj 0 xs)
  refine R.ordinary (i := 0) (x := x) (by decide) (by decide) (by decide) ?_
  exact takeSucc (tagTest 0) _ (R.base.apply₁ payload) xs (tagEq 0 0 x t)
    ((unaryComp R.base _ xs (right key)).eqTrans checked)

def axiomRow (checked : Proof Δ (.eq (.unary R.induction x) (seq w g a))) :
    Proof Δ (R.ok (cons (.numeral 1) x) w g a) := by
  let xs := R.row 1 x
  let t := Term.unary (table (step R.scanner)) (cons (.numeral 1) x)
  have key : Proof Δ (.eq (.app (.proj 0) xs) (cons (.numeral 1) x)) := .equation (.proj 0 xs)
  refine R.ordinary (i := 1) (x := x) (by decide) (by decide) (by decide) ?_
  unfold leaves choose
  refine takeZero (tagTest 0) _ _ xs (tagEq 1 0 x t) ?_
  exact takeSucc (tagTest 1) _ (R.induction.apply₁ payload) xs (tagEq 1 1 x t)
    ((unaryComp R.induction _ xs (right key)).eqTrans checked)

end TimeTravelZF.Arithmetic.Certificate.Scan.Rules