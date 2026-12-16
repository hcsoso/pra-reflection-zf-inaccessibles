import TimeTravelZF.AllowanceBound

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan

def paramRead (f : Program 3) {i j : Term n} (p : Term n)
    (h : Proof Δ (Internal.lower i (.unary .succ j))) :
    Proof Δ (.eq (.ternary .readTable i (.binary (paramTable f) i p) j)
      (.binary (paramCourse f) j p)) := by
  let d := Term.binary .sub i (.unary .succ j)
  have back := (mapTwo .sub h.symmEq (.refl d)).eqTrans (cancelAdd _ _)
  have tab := (pairFields.backTable (Δ := Δ) f i d p).eqTrans
    ((mapTwo (paramTable f) back (.refl p)).eqTrans (tableSucc f j p))
  exact (readOpen _ _ _).eqTrans ((mapOne headP tab).eqTrans (pairFields.headNode _ _))

def bodySmaller (t a : Term n) :
    Proof Δ (Internal.lower (.binary .nodeCode t a) (.unary .succ a)) :=
  fitOfGap ((addComm _ (rightGap t a)).eqTrans (nodeRightGap t a).symmEq)

def leftSmaller (t a b : Term n) :
    Proof Δ (Internal.lower (node t a b) (.unary .succ a)) :=
  extendBound (bodySmaller _ _) (fitOfGap ((addComm _ (gap a b)).eqTrans
    ((nodeGap a b).symmEq.eqTrans (nodeEq a b))))

def rightSmaller (t a b : Term n) :
    Proof Δ (Internal.lower (node t a b) (.unary .succ b)) :=
  extendBound (bodySmaller _ _) (fitOfGap ((addComm _ (rightGap a b)).eqTrans
    ((nodeRightGap a b).symmEq.eqTrans (nodeEq a b))))

namespace Rename
open Script.Scan

def key (a r : Term n) := Term.binary .pairCode a r
def entry (s : Program 2) (a r k : Term n) :=
  Term.binary (paramCourse (Renaming.step s)) (key a r) k
def args (s : Program 2) (a r k : Term n) := input (key a r)
  (.binary (paramTable (Renaming.step s)) (key a r) k) k

def index : Program 3 := .proj 0
def original := leftCode.apply₁ index
def remaining := rightCode.apply₁ index
def tag := Lowering.tagP original
def body := Lowering.bodyP original
def readAt (p q : Program 3) := readTable.apply₃ index (.proj 1) (pairCode.apply₂ p q)

def root (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (.app index (args s a r k)) (key a r)) :=
  .equation (.proj 0 (args s a r k))

def allowance (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (.app remaining (args s a r k)) r) :=
  (unaryComp .rightCode _ _ (root s a r k)).eqTrans (pairFields.right _ _)

def code (s : Program 2) (a r k : Term n) :
    Proof Δ (.eq (.app original (args s a r k)) a) :=
  (unaryComp .leftCode _ _ (root s a r k)).eqTrans (pairFields.left _ _)

def top (s : Program 2) (i : Nat) (a r k : Term n) :
    Proof Δ (.eq (.app tag (args s (tagTerm i a) r k)) (.numeral i)) :=
  (firstEq (code s _ r k)).eqTrans (headEq _ _)

def payload (s : Program 2) (i : Nat) (a r k : Term n) :
    Proof Δ (.eq (.app body (args s (tagTerm i a) r k)) a) :=
  (moreEq (code s _ r k)).eqTrans (tailEq _ _)

def read {s : Program 2} {a r k b t : Term n} {p q : Program 3}
    (hp : Proof Δ (.eq (.app p (args s a r k)) b))
    (hq : Proof Δ (.eq (.app q (args s a r k)) t))
    (lt : Proof Δ (Internal.lower (key a r) (.unary .succ (key b t)))) :
    Proof Δ (.eq (.app (readAt p q) (args s a r k)) (entry s b t k)) := by
  let xs := args s a r k
  exact (ternaryComp .readTable _ (.proj 1) _ xs (root s a r k) (.equation (.proj 1 xs))
    (binaryComp .pairCode _ _ xs hp hq)).eqTrans (paramRead (Renaming.step s) k lt)

end Rename
end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
