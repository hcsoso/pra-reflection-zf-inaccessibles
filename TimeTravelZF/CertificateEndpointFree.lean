import TimeTravelZF.CertificateEndpointSubstitution

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Assembly
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)} {w g a b x y t p q d : Term n}
variable {u v s : Program 2}

def tagDiff (j i : Nat) (d : Term n) :
    Proof Δ (reads Base.qStep (Program.sub.apply₂ (constNat 2 j) (lhs Base.current))
      (cons (.numeral i) d) (.numeral (j-i))) := by
  have e := ground (Δ := Δ) .sub j i
  rw [eval_sub] at e
  exact (binaryComp .sub _ _ _ (constantAt j _) (MP.left (root Base.qStep _))).eqTrans e

def qAtom (i j : Nat) (e : 2-i = j+1) (d : Term n) :
    Proof Δ (qfree (cons (.numeral i) d)) := by
  have h := tagDiff (Δ := Δ) 2 i d
  rw [e] at h
  exact (Unary.courseEq Base.qStep _).eqTrans
    (takeSucc _ _ _ _ h (constantAt 1 _))

def qBottom : Proof Δ (qfree (bottom : Term n)) := qAtom 0 1 rfl .zero
def qEquals (x y : Term n) : Proof Δ (qfree (equals x y)) := qAtom 1 0 rfl (cons x y)

def qJoin (i j : Nat) (lo : 2-i = 0) (hi : 4-i = j+1)
    (l : Proof Δ (qfree a)) (r : Proof Δ (qfree b)) :
    Proof Δ (qfree (cons (.numeral i) (cons a b))) := by
  let z := cons (.numeral i) (cons a b)
  let s := Base.qStep
  let xs := atRow s z
  have d := tagDiff (Δ := Δ) 2 i (cons a b)
  have f := tagDiff (Δ := Δ) 4 i (cons a b)
  rw [lo] at d
  rw [hi] at f
  have k := root (Δ := Δ) s z
  have t := tableAt (Δ := Δ) s z
  have e := nodeRightGap (Δ := Δ) (.numeral i) (cons a b)
  have u := (ternaryComp .readTable _ _ _ xs k t (MP.left (MP.right k))).eqTrans
    ((TreeScan.readBelow s (MP.descend e (nodeGap a b))).eqTrans l)
  have v := (ternaryComp .readTable _ _ _ xs k t (MP.right (MP.right k))).eqTrans
    ((TreeScan.readBelow s (MP.descend e (nodeRightGap a b))).eqTrans r)
  exact (Unary.courseEq s z).eqTrans (takeZero _ _ _ xs d (takeSucc _ _ _ xs f (bothEq u v)))

def qConj (l : Proof Δ (qfree a)) (r : Proof Δ (qfree b)) : Proof Δ (qfree (conj a b)) :=
  qJoin 2 1 rfl rfl l r

def qImp (l : Proof Δ (qfree a)) (r : Proof Δ (qfree b)) : Proof Δ (qfree (arrow a b)) :=
  qJoin 3 0 rfl rfl l r

end TimeTravelZF.Arithmetic.Certificate.Assembly
