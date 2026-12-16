import TimeTravelZF.MatrixDecrease

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def step := Source.Matrix.stepP Source.Matrix.casesP
def key (a b r : Term n) := Term.binary .pairCode (.binary .pairCode a b) r
def entry (a b r k : Term n) := Term.binary (paramCourse step) (key a b r) k
def args (a b r k : Term n) := input (key a b r) (.binary (paramTable step) (key a b r) k) k
def state (i j a b : Term n) := Term.binary .pairCode (.binary .pairCode i j) (.binary .pairCode a b)
def shift (x m r : Term n) := Term.binary .add x (.binary .sub m r)

def start (x y a b : Term n) :
    Proof Δ (.eq (output x y a b) (entry a b (.binary .pairCode a b)
      (key x y (.binary .pairCode a b)))) := by
  let ab := Term.binary .pairCode a b
  let xy := Term.binary .pairCode x y
  let xs : Fin 2 → Term n := Fin.cases ab (Fin.cases xy Fin.elim0)
  have u : Proof Δ (.eq (.app (.proj 0) xs) ab) := .equation (.proj 0 xs)
  have v : Proof Δ (.eq (.app (.proj 1) xs) xy) := .equation (.proj 1 xs)
  exact binaryComp (paramCourse step) _ _ xs (binaryComp .pairCode _ _ xs u u)
    (binaryComp .pairCode _ _ xs v u)

def root (a b r k : Term n) :
    Proof Δ (.eq (.app Rename.index (args a b r k)) (key a b r)) :=
  .equation (.proj 0 (args a b r k))

def allowance (a b r k : Term n) :
    Proof Δ (.eq (.app Rename.remaining (args a b r k)) r) :=
  (unaryComp .rightCode _ _ (root a b r k)).eqTrans (pairFields.right _ _)

def src (a b r k : Term n) :
    Proof Δ (.eq (.app Rename.original (args a b r k)) (.binary .pairCode a b)) :=
  (unaryComp .leftCode _ _ (root a b r k)).eqTrans (pairFields.left _ _)

def fst := leftCode.apply₁ Rename.original
def snd := rightCode.apply₁ Rename.original

def top (i : Nat) (a b r k : Term n) :
    Proof Δ (.eq (.app (tagP fst) (args (tagTerm i a) b r k)) (.numeral i)) := by
  have e := (unaryComp (Δ := Δ) .leftCode _ _ (src (tagTerm i a) b r k)).eqTrans (pairFields.left _ _)
  exact (firstEq e).eqTrans (headEq _ _)

def payloadL (i : Nat) (a b r k : Term n) :
    Proof Δ (.eq (.app (bodyP fst) (args (tagTerm i a) b r k)) a) := by
  have e := (unaryComp (Δ := Δ) .leftCode _ _ (src (tagTerm i a) b r k)).eqTrans (pairFields.left _ _)
  exact (moreEq e).eqTrans (tailEq _ _)

def payloadR (i : Nat) (a b r k : Term n) :
    Proof Δ (.eq (.app (bodyP snd) (args a (tagTerm i b) r k)) b) := by
  have e := (unaryComp (Δ := Δ) .rightCode _ _ (src a (tagTerm i b) r k)).eqTrans (pairFields.right _ _)
  exact (moreEq e).eqTrans (tailEq _ _)

def read {k t : Term n} {p v w : Program 3}
    (hp : Proof Δ (.eq (.app p (args a b r k)) x))
    (hv : Proof Δ (.eq (.app v (args a b r k)) y))
    (hw : Proof Δ (.eq (.app w (args a b r k)) t))
    (lt : Proof Δ (Internal.lower (key a b r) (.unary .succ (key x y t)))) :
    Proof Δ (.eq (.app (Rename.readAt (pairCode.apply₂ p v) w) (args a b r k)) (entry x y t k)) := by
  let xs := args a b r k
  exact (ternaryComp .readTable _ (.proj 1) _ xs (root a b r k) (.equation (.proj 1 xs))
    (binaryComp .pairCode _ _ xs (binaryComp .pairCode _ _ xs hp hv) hw)).eqTrans (paramRead step k lt)

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
