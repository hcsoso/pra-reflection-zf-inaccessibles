import TimeTravelZF.WitnessRules

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

open Source.Family (arg lawP atom testP lhs rhs)
variable {xs : Fin 2 → Term n} {p q u v : Program 2}

open Source.Family (challengeCode challengeLift comparisonP rawLeft rawRight)
variable {g : Program 2} {q₁ : Program 3}

def position := Source.Matrix.cons comparisonP.neg.p challengeLift.p
def testLeft := Source.Matrix.cons (Source.Family.lhs.imp Source.Family.rhs).neg.p position
def testRight := Source.Matrix.cons (Source.Family.rhs.imp Source.Family.lhs).neg.p position

def test (p q : Program 2) :=
  Source.Matrix.witnessP comparisonP.neg.p challengeCode.p
    (Source.Clause.branch (Source.Family.lhs.imp Source.Family.rhs).p (Source.Family.rhs.imp Source.Family.lhs).p position p q)

def testBoth (paths : Compare.BinderPaths q₁)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (left : Proof Δ (Checked q₁ xs p testLeft)) (right : Proof Δ (Checked q₁ xs q testRight)) :
    Proof Δ (Checked q₁ xs (test p q) challengeCode.p) := by
  refine witness (u := comparisonP.neg.p) paths (here xs comparisonP.neg.ex.p _) (shiftChallenge sc e) ?_
  exact split (u := (Source.Family.lhs.imp Source.Family.rhs).p)
    (v := (Source.Family.rhs.imp Source.Family.lhs).p) paths.toPaths (here xs comparisonP.neg.p challengeLift.p) left right

def rawBody := ((atom (.mem 0 3)).iff ((atom (.mem 0 4)).conj (arg 0 5))).neg.p
def readCtx (g : Program 2) := Source.Matrix.cons (rawLeft.iff rawRight).neg.neg.p g

def read (paths : Compare.BinderPaths q₁)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (mem : Proof Δ (Has xs g (lawP 2 3 4).p)) (child : Proof Δ (Checked q₁ xs p (readCtx g))) :
    Proof Δ (Checked q₁ xs (Source.Clause.openP rawBody (constNat 2 0) g p) g) :=
  instantiate (j := 0) (u := rawBody) (v := (rawLeft.iff rawRight).neg.p)
    paths mem (openRaw sc e) child

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
