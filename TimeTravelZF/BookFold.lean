import TimeTravelZF.BookExpr

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Partial
open Source.Quote Library.Encode
variable {w a b c d : Term n} {k : Nat} {xs : Fin k → Term n} {p q : Program k}
open Rename
def step (lo hi : Program 2) : Program 3 :=
  let i : Program 3 := .proj 0
  let k := tagP i
  let p := bodyP i
  let read := fun x => readTable.apply₃ i (.proj 1) x
  let a := read (leftCode.apply₁ p)
  let b := read (rightCode.apply₁ p)
  let test := fun j => ifLt k (constNat 3 j)
  test 1 (lo.apply₂ p (.proj 2)) (test 2 (hi.apply₂ p (.proj 2))
    (test 3 (incP (read p)) (test 4 (combineP false a b) (combineP true a b))))

variable (lo hi : Program 2)
def atCode (x w : Term n) := Term.binary (paramCourse (step lo hi)) x w
def inputs (x w : Term n) := input x (.binary (paramTable (step lo hi)) x w) w
def first (x w : Term n) : Proof Δ (.eq (.app (.proj 0) (inputs lo hi x w)) x) :=
  .equation (.proj 0 _)
def index (j : Nat) (a w : Term n) :
    Proof Δ (.eq (.app (tagP (.proj 0)) (inputs lo hi (tagTerm j a) w)) (.numeral j)) :=
  (firstEq (first lo hi _ _)).eqTrans (headEq _ _)
def data (j : Nat) (a w : Term n) :
    Proof Δ (.eq (.app (bodyP (.proj 0)) (inputs lo hi (tagTerm j a) w)) a) :=
  (moreEq (first lo hi _ _)).eqTrans (tailEq _ _)
def get {lo hi : Program 2} {p : Program 3} (arg : Proof Δ (.eq (.app p (inputs lo hi x w)) a))
    (lt : Proof Δ (Internal.lower x (.unary .succ a))) :
    Proof Δ (.eq (.app (readTable.apply₃ (.proj 0) (.proj 1) p) (inputs lo hi x w)) (atCode lo hi a w)) :=
  (ternaryComp .readTable _ (.proj 1) _ (inputs lo hi x w) (first lo hi x w)
    (.equation (.proj 1 _)) arg).eqTrans (paramRead (step lo hi) w lt)


def lowEq (a w : Term n) :
    Proof Δ (.eq (atCode lo hi (tagTerm 0 a) w) (.binary lo a w)) :=
  (courseEquation (step lo hi) (tagTerm 0 a) w).eqTrans (takeLt 0 _ (index lo hi 0 a w)
    (binaryComp lo _ (.proj 2) (inputs lo hi _ w) (data lo hi 0 a w) (.equation (.proj 2 _))))

def highEq (a w : Term n) :
    Proof Δ (.eq (atCode lo hi (tagTerm 1 a) w) (.binary hi a w)) := by
  have k := index (Δ := Δ) lo hi 1 a w
  exact (courseEquation (step lo hi) _ w).eqTrans (skipLt 1 0 _ k (takeLt 1 _ k
    (binaryComp hi _ (.proj 2) (inputs lo hi _ w) (data lo hi 1 a w) (.equation (.proj 2 _)))))

def succEq {t : E n} (e : Proof Δ (.eq (atCode lo hi a w) (encode t))) :
    Proof Δ (.eq (atCode lo hi (tagTerm 2 a) w) (encode (inc t))) := by
  have k := index (Δ := Δ) lo hi 2 a w
  have u := get (data (Δ := Δ) lo hi 2 a w) (bodySmaller _ _)
  exact (courseEquation (step lo hi) _ w).eqTrans
    (skipLt 1 1 _ k (skipLt 2 0 _ k (takeLt 2 _ k (incEq (u.eqTrans e)))))

def binEq (m : Bool) {t u : E n} (e : Proof Δ (.eq (atCode lo hi a w) (encode t)))
    (f : Proof Δ (.eq (atCode lo hi b w) (encode u))) :
    Proof Δ (.eq (atCode lo hi (joinCode (key m) a b) w) (encode (combine m t u))) := by
  let ys := inputs lo hi (joinCode (key m) a b) w
  have k := index (Δ := Δ) lo hi (key m) (.binary .pairCode a b) w
  have p := data (Δ := Δ) lo hi (key m) (.binary .pairCode a b) w
  have l := get ((unaryComp .leftCode _ ys p).eqTrans (pairFields.left _ _)) (leftSmaller _ _ _)
  have r := get ((unaryComp .rightCode _ ys p).eqTrans (pairFields.right _ _)) (rightSmaller _ _ _)
  have out := combineEq m (l.eqTrans e) (r.eqTrans f)
  refine (courseEquation (step lo hi) _ w).eqTrans ?_
  cases m
  · exact skipLt 1 2 _ k (skipLt 2 1 _ k (skipLt 3 0 _ k (takeLt 3 _ k out)))
  · exact skipLt 1 3 _ k (skipLt 2 2 _ k (skipLt 3 1 _ k (skipLt 4 0 _ k out)))
end Partial
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
