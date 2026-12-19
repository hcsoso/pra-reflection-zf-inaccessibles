import TimeTravelZF.BoundaryTISpecializeRefute
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

open Matrix (objects numbers)
variable {x y a b : Term n} {p j : Nat}

def dropTag (e : Proof Δ (.eq x (tagTerm j a))) : Proof Δ (.eq (tl x) a) :=
  (mapOne .rightCode (mapOne .pred e)).eqTrans (Script.Scan.tailEq _ _)

def lhs (x : Term n) := Term.unary .leftCode (tl x)
def rhs (x : Term n) := Term.unary .rightCode (tl x)

def takeL (e : Proof Δ (.eq x (joinCode j a b))) : Proof Δ (.eq (lhs x) a) :=
  (mapOne .leftCode (dropTag e)).eqTrans (pairFields.left _ _)

def takeR (e : Proof Δ (.eq x (joinCode j a b))) : Proof Δ (.eq (rhs x) b) :=
  (mapOne .rightCode (dropTag e)).eqTrans (pairFields.right _ _)

def strip : Nat → Term n → Term n
  | 0, x => x
  | k+1, x => strip k (tl x)

def stripO {x : Term n} (xs : List (Term n)) (d : Nat) (A : F) (k : Nat)
    (e : Proof Δ (.eq x (formula xs d (objects k A)))) :
    Proof Δ (.eq (strip k x) (formula xs d A)) := by
  match k with
  | 0 => exact e
  | k+1 => exact stripO xs d A k (dropTag (j := 10) e)
termination_by structural k

def stripN {x : Term n} (xs : List (Term n)) (d : Nat) (A : F) (k : Nat)
    (e : Proof Δ (.eq x (formula xs d (numbers k A)))) :
    Proof Δ (.eq (strip k x) (formula xs (d+k) A)) := by
  match k with
  | 0 => exact e
  | k+1 =>
    rw [show d+(k+1) = d+1+k by omega]
    exact stripN xs (d+1) A k (dropTag (j := 11) e)
termination_by structural k

def rowAt : Nat → Term n → Term n
  | 0, x => lhs x
  | k+1, x => rowAt k (rhs x)

def projectRow {x : Term n} (xs : List (Term n)) (d : Nat) (B : F) (k : Nat)
    (i : Nat) (lt : i < k) (e : Proof Δ (.eq x (formula xs d (Matrix.rows k B)))) :
    Proof Δ (.eq (rowAt (k-1-i) x) (formula xs d (Rows.represents (.var i) i))) := by
  match k with
  | 0 => omega
  | k+1 =>
    rw [Matrix.rows,formula] at e
    by_cases h : i = k
    · subst i
      rw [show k+1-1-k = 0 by omega]
      exact takeL e
    · rw [show k+1-1-i = k-1-i+1 by omega]
      exact projectRow xs d B k i (by omega) (takeR e)
termination_by structural k

def valueAt (x : Term n) := Term.binary numberAt .zero (lhs (lhs (tl x)))

def projectValue (xs : List (Term n)) (d : Nat) (j : Nat) (hj : j < xs.length)
    (e : Proof Δ (.eq x (formula xs d (Rows.represents (.var (d+j)) (d+j))))) :
    Proof Δ (.eq (valueAt x) xs[j]) := by
  rw [Rows.represents,formula,formula,formula,term] at e
  have a := takeL (takeL (dropTag e))
  have b : plug xs d (d+j) = numeral xs[j] := by
    simp [plug,show ¬ d+j < d by omega,argument,List.getElem?_eq_getElem hj]
  rw [b] at a
  exact (mapTwo numberAt (.refl .zero) a).eqTrans (Literal.atFrame _ _)


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
