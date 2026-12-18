import TimeTravelZF.BoundaryEdgeTests
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

namespace Target
open Script.Scan TreeScan TreeScan.Travel.Inputs.Archive
variable {d r x y j : Term n}

namespace Small
open Travel.Grid
open Source (cell)

variable {g : Edges} {u v : Bool}

def glueB (g : Edges) (i j : Bool) := ((i == j) || has g i j) || has g j i
def bridgeB (g : Edges) (k i j : Bool) := has g i j || (has g i k && has g k j)
def witnessB (g : Edges) (i j x y : Bool) := has g i x && has g y j
def arrowsB (g : Edges) (i j : Bool) : Edges → Bool
  | [] => false
  | (x,y) :: t => witnessB g i j x y || arrowsB g i j t

def glueAt (g : Edges) (i j : Bool) :
    Proof Δ (test (.binary Travel.Grid.glue (edge i j) (code g)) (glueB g i j)) := by
  let xs : Fin 2 → Term n := Fin.cases (edge i j) (Fin.cases (code g) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (edge i j)) := .equation (.proj 0 xs)
  have h : Proof Δ (.eq (.app (.proj 1) xs) (code g)) := .equation (.proj 1 xs)
  exact eitherBit (eitherBit (eqBit i j (left e) (right e))
    (relBit g i j h (left e) (right e))) (relBit g j i h (right e) (left e))

def bridgeAt (g : Edges) (k i j : Bool) :
    Proof Δ (test (.binary Travel.Grid.bridge (edge i j) (pair (bit k) (code g))) (bridgeB g k i j)) := by
  let xs : Fin 2 → Term n := Fin.cases (edge i j) (Fin.cases (pair (bit k) (code g)) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (edge i j)) := .equation (.proj 0 xs)
  have h : Proof Δ (.eq (.app (.proj 1) xs) (pair (bit k) (code g))) := .equation (.proj 1 xs)
  exact eitherBit (relBit g i j (right h) (left e) (right e))
    (both (relBit g i k (right h) (left e) (left h)) (relBit g k j (right h) (left h) (right e)))

def witnessAt (g : Edges) (i j x y : Bool) :
    Proof Δ (test (.binary witness (edge x y) (pair (edge i j) (code g))) (witnessB g i j x y)) := by
  let xs : Fin 2 → Term n := Fin.cases (edge x y) (Fin.cases (pair (edge i j) (code g)) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (edge x y)) := .equation (.proj 0 xs)
  have h : Proof Δ (.eq (.app (.proj 1) xs) (pair (edge i j) (code g))) := .equation (.proj 1 xs)
  exact both (relBit g i x (right h) (left (left h)) (left e))
    (relBit g y j (right h) (right e) (right (left h)))

def anyCons {f : Program 2} (e : Proof Δ (test (.binary f x a) u))
    (h : Proof Δ (test (.binary (Lists.existsIn f) t a) v)) :
    Proof Δ (test (.binary (Lists.existsIn f) (cell x t) a) (u || v)) := by
  let xs : Fin 3 → Term n := Fin.cases x
    (Fin.cases (.binary (Lists.existsIn f) t a) (Fin.cases a Fin.elim0))
  have head := binaryComp (Δ := Δ) f (.proj 0) (.proj 2) xs
    (.equation (.proj 0 xs)) (.equation (.proj 2 xs))
  exact via (foldCons (.zero 1) (anyStep f) x t a)
    (eitherBit (via head e) (via (.equation (.proj 1 xs)) h))

def anyAt (g : Edges) (i j : Bool) (l : Edges) :
    Proof Δ (test (.binary (Lists.existsIn witness) (code l) (pair (edge i j) (code g)))
      (arrowsB g i j l)) := by
  match l with
  | [] => exact neOne ((foldNil (.zero 1) (anyStep witness) _).eqTrans (.equation (.zero _)))
  | (x,y) :: t => exact anyCons (witnessAt g i j x y) (anyAt g i j t)

def arrowsAt (g l : Edges) (i j : Bool) :
    Proof Δ (test (.binary arrows (edge i j) (pair (code g) (code l))) (arrowsB g i j l)) := by
  let xs : Fin 2 → Term n := Fin.cases (edge i j) (Fin.cases (pair (code g) (code l)) Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) xs) (edge i j)) := .equation (.proj 0 xs)
  have h : Proof Δ (.eq (.app (.proj 1) xs) (pair (code g) (code l))) := .equation (.proj 1 xs)
  exact via (binaryComp (Lists.existsIn witness) _ _ xs (right h)
    (binaryComp .pairCode _ _ xs e (left h))) (anyAt g i j l)
end Small
end Target

end TimeTravelZF.Inaccessible.Deduction
