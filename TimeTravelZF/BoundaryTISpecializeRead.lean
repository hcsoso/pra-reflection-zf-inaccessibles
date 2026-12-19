import TimeTravelZF.BoundaryTISpecializeProject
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

variable {x g i : Term n} {xs ys : List (Term n)}

def base (A : Signed.Formula) (k : Nat) := Matrix.objects (k+1) (body A k)
def schema (A : Signed.Formula) (k l : Nat) := Matrix.numbers l (base A k)
def principal (A : Signed.Formula) (k l : Nat) (xs : List (Term n)) :=
  formula xs 1 (schema A k l)
def instanceAt (A : Signed.Formula) (k l : Nat) (xs : List (Term n)) (i : Term n) :=
  formula (i::xs) 0 (schema A k l)

def root (k l : Nat) (x : Term n) :=
  strip (k+1) (strip l (.unary .leftCode (TreeScan.argument x)))

def saved (k l : Nat) (x : Term n) :=
  (List.range (k-(1+l))).map fun j => valueAt (rowAt (k-1-(1+l+j)) (root k l x))

structure Same (Δ : List (Formula n)) (xs ys : List (Term n)) where
  len : xs.length = ys.length
  get : ∀ j (h : j < xs.length), Proof Δ (.eq xs[j] (ys.get ⟨j,len ▸ h⟩))

def Same.cons (h : Same Δ xs ys) {i j : Term n} (e : Proof Δ (.eq i j)) :
    Same Δ (i::xs) (j::ys) := by
  refine ⟨congrArg Nat.succ h.len,?_⟩
  intro p hp
  cases p with
  | zero => exact e
  | succ p => exact h.get p (Nat.lt_of_succ_lt_succ hp)

def readBack (A : Signed.Formula) (k l : Nat) (len : 1+l+xs.length = k)
    (e : Proof Δ (.eq (.unary .leftCode (TreeScan.argument x)) (principal A k l xs))) :
    Same Δ (saved k l x) xs := by
  have h := stripN xs 1 (base A k) l e
  have a := stripO xs (1+l) (body A k) (k+1) h
  have size : (saved k l x).length = xs.length := by
    simp only [saved,List.length_map,List.length_range]
    omega
  refine ⟨size,?_⟩
  intro j hj
  have lt : j < xs.length := size ▸ hj
  have r := projectRow xs (1+l) (Matrix.payload A k) k (1+l+j) (by omega) a
  simp only [saved,List.getElem_map,List.getElem_range]
  exact projectValue xs (1+l) j lt r


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
