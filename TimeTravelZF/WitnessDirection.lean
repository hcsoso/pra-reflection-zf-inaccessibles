import TimeTravelZF.WitnessKeep

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Witness
open Script.Scan ZF.Bisimulation Rename Lowering
open Source.Schema (selectP relationP)
open Transfer (atMap)

variable {a b x y d r k : Term n} {s : Program 2} {c j : Nat}

open Source.Family (comparisonP challengeCode lawP forwardCode reverseCode comparisonOut)
variable {xs : Fin 2 → Term n} {p g u v h l : Program 2} {q : Program 3}

def triple (x y z : Program 2) :=
  Source.Matrix.cons x (Source.Matrix.cons y (Source.Matrix.cons z Source.Family.nil.p))

def reduced (x y : Program 2) := triple x (fixed 8 y) (lawP 1 2 3).p
def branchCtx (x y : Program 2) := Source.Matrix.cons (fixed 8 (implies x y)) position

def direction (x y child : Program 2) :=
  let a := both x (fixed 8 y)
  let g := branchCtx x y
  let h := Source.Matrix.cons a g
  let l := Source.Matrix.cons x (Source.Matrix.cons (fixed 8 y) h)
  Source.Matrix.flipP a g (Source.Matrix.unpackP x (fixed 8 y) h (Source.weakenP child l))

def branchProof (paths : Compare.Paths q) (five : Includes (Keep.rule 5) q)
    (x y : Program 2) (prev : Proof Δ (Checked q xs p (reduced x y))) :
    Proof Δ (Checked q xs (direction x y p) (branchCtx x y)) := by
  let a := both x (fixed 8 y)
  let g := branchCtx x y
  let h := Source.Matrix.cons a g
  let l := Source.Matrix.cons x (Source.Matrix.cons (fixed 8 y) h)
  have len : Length h 5 := .more (.more (.more (.more (.more .nil))))
  refine flip paths five (u := a) (here xs _ position) (self xs len) ?_
  refine unpack paths (u := x) (v := fixed 8 y) (here xs a g) ?_
  have law : Proof Δ (Has xs position (lawP 1 2 3).p) :=
    later _ (later _ (here xs _ Source.Family.nil.p))
  have last : Proof Δ (Has xs l (lawP 1 2 3).p) := later _ (later _ (later _ (later _ law)))
  have sub : Proof Δ (Sub xs l 3 (reduced x y)) :=
    add (here xs x _) (add (later x (here xs (fixed 8 y) h)) (add last (done xs l)))
  exact keep paths.keep sub prev

def premises := Source.Matrix.cons (lawP 0 1 2).p
  (Source.Matrix.cons comparisonP.all.neg.p Source.Family.nil.p)

def compareWith (left right : Program 2) :=
  let x := Source.Family.lhs.p
  let y := Source.Family.rhs.p
  let a := comparisonP.neg.ex.p
  Source.Matrix.flipP a premises (Source.weakenP
    (test (direction x y left) (direction y x right)) (Source.Matrix.cons a premises))

def compareProof (paths : Compare.BinderPaths q) (two : Includes (Keep.rule 2) q)
    (five : Includes (Keep.rule 5) q)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (left : Proof Δ (Checked q xs p forwardCode.p)) (right : Proof Δ (Checked q xs l reverseCode.p)) :
    Proof Δ (Checked q xs (compareWith p l) premises) := by
  let x := Source.Family.lhs.p
  let y := Source.Family.rhs.p
  let b := comparisonP.neg.ex.p
  let t := Source.Matrix.cons b premises
  have len : Length t 3 := .more (.more (.more .nil))
  have sub : Proof Δ (Sub xs t 2 challengeCode.p) :=
    add (here xs b premises) (add (later b (here xs (lawP 0 1 2).p _)) (done xs t))
  refine flip paths.toPaths paths.keep (u := b)
    (later (lawP 0 1 2).p (here xs comparisonP.all.neg.p _)) (self xs len) ?_
  exact keep two sub (testBoth paths sc e (branchProof paths.toPaths five x y left)
    (branchProof paths.toPaths five y x right))

def comparison (paths : Compare.BinderPaths q) (two : Includes (Keep.rule 2) q)
    (five : Includes (Keep.rule 5) q)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (left : Proof Δ (Checked q xs (Source.Family.forward forwardCode).p forwardCode.p))
    (right : Proof Δ (Checked q xs (Source.Family.backward reverseCode).p reverseCode.p)) :
    Proof Δ (Checked q xs comparisonOut.p premises) :=
  compareProof paths two five sc e left right

end TreeScan.Witness

end TimeTravelZF.Aux.Replay.Numeric.Internal
