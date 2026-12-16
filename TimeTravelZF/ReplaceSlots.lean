import TimeTravelZF.SeparateComplete

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Replace
open Script.Scan Lowering ZF.Bisimulation Witness
open Source.Family (atom pairP uniqueP functionalP outputP imageP hitP boundP filterP)
open Source.Schema (selectP relationP prepend)
open Separate (Change lifting opening)
open Transfer (atMap)
local notation "C" => Source.Matrix.cons

variable {a b d k x y : Term n} {xs : Fin 2 → Term n}
variable {s p g u v f h : Program 2} {q : Program 3}
variable {c j l m : Nat} {σ : Nat → Nat}

def head (i : Nat) (s : Program 2) :
    Proof Δ (.eq (.binary (prepend i s) .zero .zero) (.numeral i)) :=
  (Align.prependEq i s _ _).eqTrans (zeroBranch _ _)

def tail (i : Nat) (s : Program 2) (x : Term n) :
    Proof Δ (.eq (.binary (prepend i s) (.unary .succ x) .zero) (.binary s x .zero)) :=
  (Align.prependEq i s _ _).eqTrans ((succBranch _ _ _).eqTrans
    (mapTwo s (predSucc x) (.refl _)))

/-- A certified composition on the tail extends across one additional
distinguished slot by checking the new head separately. -/
def extend (t : Fusion.Scheme) (i r : Nat)
    (slot : ∀ {m : Nat} {Γ : List (Formula m)}, Slot Γ t.second t.offset t.arg i r) :
    Fusion.Scheme := by
  refine ⟨prepend i t.first,t.second,prepend r t.direct,t.offset,t.arg,?_⟩
  intro n Γ x
  refine Match.byFlag x ?_ ?_
  · have e : Proof (.eq x .zero :: Γ) (.eq x .zero) := assumeEq
    have l := (mapTwo (prepend i t.first) e (.refl _)).eqTrans (head _ _)
    have h := (mapTwo (prepend r t.direct) e (.refl _)).eqTrans (head _ _)
    exact (mapThree (underBinders t.second) l (.refl _) (.refl _)).eqTrans
      (Proof.eqTrans slot h.symmEq)
  · let y := Term.unary .pred x
    have e : Proof (.eq x (.unary .succ y) :: Γ) (.eq x (.unary .succ y)) := assumeEq
    have l := (mapTwo (prepend i t.first) e (.refl _)).eqTrans (tail _ _ y)
    have h := (mapTwo (prepend r t.direct) e (.refl _)).eqTrans (tail _ _ y)
    exact (mapThree (underBinders t.second) l (.refl _) (.refl _)).eqTrans
      ((t.law y).eqTrans h.symmEq)

def relation (t : Change s c j l m σ) (i r : Nat) :=
  extend (t.scheme r) i (σ i) (t.index i)

def bound (i r l : Nat) : Raise.Bound (relationP i r l) (i+(r+l)) := by
  apply Transfer.prependBound (by omega)
  intro n Γ x b
  exact extendBound (Raise.addLeft x (Raise.numeralLe (r+l) (i+(r+l)) (by omega)))
    (Separate.anyBound r l x b)

def move (t : Change s c j l m σ) (i r : Nat)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    On Δ xs s c j (pairP i r (l+1)).p (pairP (σ i) (σ r) (m+1)).p :=
  Witness.change (Transfer.pair _ _ _ sc e) (Transfer.pair _ _ _ sc e)
    (fuse (relation t i r) (bound i r (l+1)) sc)

def same (t : Change s c j l m σ) (xs : Fin 2 → Term n) (i r : Nat) :
    On Δ xs s c j (atom (sameAt i r)).p (atom (sameAt (σ i) (σ r))).p := by
  refine Witness.change (Ax.quoteAtom xs 0 (by decide) i r) (Ax.quoteAtom xs 0 (by decide) _ _) ?_
  intro u v room lev dat
  exact (Rename.Target.atRenderedAtom s 0 (by decide) _ _ u v room).eqTrans
    (mapOne (Source.render templates) (mapTwo .nodeCode (.refl _)
      (mapTwo .pairCode (slotAt (t.index i) lev dat) (slotAt (t.index r) lev dat))))

def all (h : On Δ xs s (c+1) j u v) :
    On Δ xs s c j (fixed 8 (fixed 10 (fixed 8 u))) (fixed 8 (fixed 10 (fixed 8 v))) :=
  Witness.negP (Witness.exP (Witness.negP h))

end TreeScan.Replace

end TimeTravelZF.Aux.Replay.Numeric.Internal
