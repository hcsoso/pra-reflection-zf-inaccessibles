import TimeTravelZF.BoundaryEdgeLogic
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

def count (wide : Bool) : Term n := .unary .succ (bit wide)
def slots (wide : Bool) : Term n := cell .zero (if wide then cell .one .zero else .zero)
def line (i : Bool) (wide : Bool) : Edges :=
  (i,false) :: (if wide then [(i,true)] else [])
def square (wide : Bool) : Edges :=
  if wide then [(false,false),(false,true),(true,false),(true,true)] else [(false,false)]

def slotsEq (wide : Bool) : Proof Δ (.eq (indices (count wide)) (slots wide)) := by
  cases wide with
  | false => exact indicesOne
  | true =>
    exact (indicesNext .one).eqTrans ((mapTwo Lists.append indicesOne (.refl _)).eqTrans
      ((Travel.catCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (Travel.catNil _))))

def lineEq (wide i : Bool) :
    Proof Δ (.eq (Travel.Grid.row (slots wide) (bit i)) (code (line i wide))) := by
  cases wide with
  | false => exact (rowCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (Travel.mappedNil _ _))
  | true =>
    exact (rowCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
      ((rowCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (Travel.mappedNil _ _))))

def rowsNil (h : Term n) : Proof Δ (.eq (rows .zero h) .zero) :=
  (foldNil (.zero 1) rowsStep h).eqTrans (.equation (.zero _))

def gridEq (wide : Bool) :
    Proof Δ (.eq (rows (slots wide) (slots wide)) (code (square wide))) := by
  cases wide with
  | false =>
    exact (rowsCons _ _ _).eqTrans ((mapTwo Lists.append (lineEq false false) (rowsNil _)).eqTrans
      (nilRight _))
  | true =>
    have tail := (rowsCons (Δ := Δ) .one .zero (slots true)).eqTrans
      ((mapTwo Lists.append (lineEq true true) (rowsNil _)).eqTrans (nilRight _))
    exact (rowsCons _ _ _).eqTrans ((mapTwo Lists.append (lineEq true false) tail).eqTrans
      ((Travel.catCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _)
        ((Travel.catCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (Travel.catNil _))))))

def keep (p : Bool → Bool → Bool) : Edges → Edges
  | [] => []
  | (i,j) :: t => if p i j then (i,j) :: keep p t else keep p t

def keepStep {f : Program 2} (i j : Bool) (t : Edges)
    (h : Proof Δ (test (.binary f (edge i j) a) u))
    (ih : Proof Δ (.eq (chosen f (code t) a) (code g))) :
    Proof Δ (.eq (chosen f (code ((i,j)::t)) a) (code (if u then (i,j)::g else g))) := by
  cases u with
  | false => exact (Travel.Grid.skip h _).eqTrans ih
  | true => exact (Travel.Grid.take h _).eqTrans (mapTwo .nodeCode (.refl _) ih)

def keepEq (f : Program 2) (p : Bool → Bool → Bool) (a : Term n)
    (check : ∀ i j, Proof Δ (test (.binary f (edge i j) a) (p i j))) (l : Edges) :
    Proof Δ (.eq (chosen f (code l) a) (code (keep p l))) := by
  match l with
  | [] => exact emptyFilter _ _
  | (i,j) :: t => exact keepStep i j t (check i j) (keepEq f p a check t)

def select (w : Bool) (p : Bool → Bool → Bool) := keep p (square w)

def filterEq (w : Bool) (f : Program 2) (p : Bool → Bool → Bool) (a : Term n)
    (check : ∀ i j, Proof Δ (test (.binary f (edge i j) a) (p i j))) :
    Proof Δ (.eq (Travel.Grid.address f (count w) a) (code (select w p))) := by
  have h := (mapTwo (Lists.fold (.zero 1) rowsStep) (slotsEq (Δ := Δ) w) (slotsEq w)).eqTrans
    (gridEq w)
  exact (selectEq f _ _).eqTrans ((mapTwo (Lists.selectBy f) h (.refl _)).eqTrans
    (keepEq f p a check _))
end Small
end Target

end TimeTravelZF.Inaccessible.Deduction
