import TimeTravelZF.BoundaryOpeningGraph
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
abbrev Edges := List (Bool × Bool)
variable {g : Edges} {u v : Bool}

def bit (u : Bool) : Term n := if u then .one else .zero
def edge (i j : Bool) : Term n := pair (bit i) (bit j)
def code : Edges → Term n
  | [] => .zero
  | (i,j) :: l => cell (edge i j) (code l)
def has : Edges → Bool → Bool → Bool
  | [], _, _ => false
  | (i,j) :: l, a,b => ((i == a) && (j == b)) || has l a b

def claim (P : Formula n) (b : Bool) := if b then P else P.neg
def test (x : Term n) (b : Bool) := claim (.eq x .one) b

def via (e : Proof Δ (.eq x y)) (h : Proof Δ (test y u)) : Proof Δ (test x u) := by
  cases u with
  | false => exact appNe e h
  | true => exact e.eqTrans h

def constTest (b : Bool) : Proof Δ (test (bit b) b) := by
  cases b with
  | true => exact .refl _
  | false => exact neOne (.refl _)

def sameBit (i j : Bool) : Proof Δ (claim (.eq (bit i) (bit j)) (i == j)) := by
  cases i <;> cases j
  · exact .refl _
  · exact neOne (.refl _)
  · exact .succNotZero _
  · exact .refl _

def sameEdge (i j a b : Bool) :
    Proof Δ (claim (.eq (edge i j) (edge a b)) ((i == a) && (j == b))) := by
  by_cases l : i = a
  · subst a
    by_cases r : j = b
    · subst b
      simp only [beq_self_eq_true,Bool.and_self]
      exact .refl _
    · simp only [beq_self_eq_true,Bool.true_and,beq_eq_false_iff_ne.mpr r]
      have no := sameBit (Δ := Δ) j b
      rw [beq_eq_false_iff_ne.mpr r] at no
      exact .impIntro (.impElim (PRA.under _ no)
        (((pairFields.right (bit i) (bit j)).symmEq.eqTrans (mapOne .rightCode assumeEq)).eqTrans
          (pairFields.right (bit i) (bit b))))
  · simp only [beq_eq_false_iff_ne.mpr l,Bool.false_and]
    have no := sameBit (Δ := Δ) i a
    rw [beq_eq_false_iff_ne.mpr l] at no
    exact .impIntro (.impElim (PRA.under _ no)
      (((pairFields.left (bit i) (bit j)).symmEq.eqTrans (mapOne .leftCode assumeEq)).eqTrans
        (pairFields.left (bit a) (bit b))))

def memStep (eq : Proof Δ (claim (.eq x y) u)) (tail : Proof Δ (claim (Travel.mem t y) v)) :
    Proof Δ (claim (Travel.mem (cell x t) y) (u || v)) := by
  cases u with
  | true =>
    exact (mapTwo Lists.member (.refl _) (Proof.symmEq eq)).eqTrans (Travel.memHead _ _)
  | false =>
    cases v with
    | true => exact Travel.memTail _ tail
    | false =>
      exact .impIntro (splitMem (x := x) (g := t) (a := y) assumeEq
        (PRA.under _ eq) (PRA.under _ tail))

def member (g : Edges) (i j : Bool) :
    Proof Δ (test (.binary Lists.member (code g) (edge i j)) (has g i j)) := by
  match g with
  | [] => exact nilFalse _
  | (a,b) :: t => exact memStep (v := has t i j) (sameEdge a b i j) (member t i j)

variable {m : Nat} {xs : Fin m → Term n} {f q : Program m}

def both (h : Proof Δ (test (.app f xs) u)) (k : Proof Δ (test (.app q xs) v)) :
    Proof Δ (test (.app (andP f q) xs) (u && v)) := by
  cases u with
  | true => exact via (Orient.selectYes h (.refl _)) k
  | false => exact neOne (Orient.selectNo h (numeralEquation xs 0))

def eitherBit (h : Proof Δ (test (.app f xs) u)) (k : Proof Δ (test (.app q xs) v)) :
    Proof Δ (test (.app (orP f q) xs) (u || v)) := by
  cases u with
  | true => exact Orient.selectYes h (numeralEquation xs 1)
  | false => exact via (Orient.selectNo h (.refl _)) k

def eqBit (i j : Bool) (a : Proof Δ (.eq (.app f xs) (bit i)))
    (b : Proof Δ (.eq (.app q xs) (bit j))) :
    Proof Δ (test (.app (equalP f q) xs) (i == j)) := by
  by_cases h : i = j
  · subst j
    rw [beq_self_eq_true]
    exact Orient.equalYes a b
  · have e := sameBit (Δ := Δ) i j
    rw [beq_eq_false_iff_ne.mpr h] at e ⊢
    exact Orient.equalNo a b e

def relBit {xs : Fin 2 → Term n} {es l r : Program 2} (g : Edges) (i j : Bool)
    (e : Proof Δ (.eq (.app es xs) (code g)))
    (a : Proof Δ (.eq (.app l xs) (bit i))) (b : Proof Δ (.eq (.app r xs) (bit j))) :
    Proof Δ (test (.app (rel es l r) xs) (has g i j)) :=
  via (binaryComp Lists.member _ _ xs e (binaryComp .pairCode _ _ xs a b)) (member g i j)
end Small
end Target

end TimeTravelZF.Inaccessible.Deduction
