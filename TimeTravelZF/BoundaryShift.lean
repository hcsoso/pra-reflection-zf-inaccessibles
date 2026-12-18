import TimeTravelZF.BoundaryPasteCoverage
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Paste
open Travel View Journey
variable {z d u v w m r l g : Term n}

def mapLaw (f q : Program 2) : Law where
  claim g k _ := .eq (mapped f g k) (mapped q g k)
  free _ _ _ := .eq _ _
  subst := by intros; simp only [mapped,Formula.subst,Term.subst_binary]

def mapRules (f q : Program 2)
    (h : ∀ {n : Nat} {Δ : List (Formula n)} (x k : Term n),
      Proof Δ (.eq (.binary f x k) (.binary q x k))) : (mapLaw f q).Rules where
  nil k _ := (mappedNil f k).eqTrans (mappedNil q k).symmEq
  cons x g k _ ih := (mappedCons f x g k).eqTrans
    ((mapTwo .nodeCode (h x k) ih).eqTrans (mappedCons q x g k).symmEq)

def shiftAt (x k : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.shift 0) x k) (plus k x)) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases k Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have b : Proof Δ (.eq (.app (.proj 1) xs) k) := .equation (.proj 1 xs)
  have test := (binaryComp .sub _ _ xs (numeralEquation xs 0) a).eqTrans (zeroSub x)
  exact takeZero _ _ _ xs test (binaryComp .add _ _ xs b a)

def shiftList (g k : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.slots 0) g k) (shift g k)) := by
  let f : Program 2 := add.apply₂ (.proj 1) (.proj 0)
  refine (mapLaw (Machine.Trip.shift 0) f).prove (mapRules _ _ ?_) g k .zero
  intro n Γ x y
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases y Fin.elim0)
  exact (shiftAt x y).eqTrans (binaryComp .add (.proj 1) (.proj 0) xs
    (.equation (.proj 1 xs)) (.equation (.proj 0 xs))).symmEq

def edgeAt (both : Bool) (x k : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.edge 0 both) x k)
      (.binary (if both then Anchor.shiftPair else Agreement.shiftSecond) x k)) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases k Fin.elim0)
  have a : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have b : Proof Δ (.eq (.app (.proj 1) xs) k) := .equation (.proj 1 xs)
  have l := unaryComp .leftCode _ xs a
  have r := unaryComp .rightCode _ xs a
  have u := (binaryComp (Machine.Trip.shift 0) _ _ xs l b).eqTrans (shiftAt _ _)
  have v := (binaryComp (Machine.Trip.shift 0) _ _ xs r b).eqTrans (shiftAt _ _)
  have j := binaryComp .add _ _ xs b l
  have z := binaryComp .add _ _ xs b r
  cases both with
  | false => exact (binaryComp .pairCode _ _ xs l v).eqTrans (binaryComp .pairCode _ _ xs l z).symmEq
  | true => exact (binaryComp .pairCode _ _ xs u v).eqTrans (binaryComp .pairCode _ _ xs j z).symmEq

def edges (g k : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.shifted 0 true) g k) (.binary shiftedEdges g k)) :=
  (mapLaw (Machine.Trip.edge 0 true) Anchor.shiftPair).prove (mapRules _ _ (edgeAt true)) g k .zero

def half (g k : Term n) :
    Proof Δ (.eq (.binary (Machine.Trip.shifted 0 false) g k) (mapped Agreement.shiftSecond g k)) :=
  (mapLaw (Machine.Trip.edge 0 false) Agreement.shiftSecond).prove (mapRules _ _ (edgeAt false)) g k .zero
end Paste

end TimeTravelZF.Inaccessible.Deduction.Sequence
