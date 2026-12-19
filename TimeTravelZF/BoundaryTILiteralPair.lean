import TimeTravelZF.BoundaryTILiteralThree
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Literal
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)

open TreeScan.Travel.Agreement
variable {q : Program 3} {i g d : Term n} {o : Nat}

def afterPair (P : F) (x y : Nat) := (P.rename (ZF.up (ZF.push x id))).inst y

structure Pair (o : Nat) where
  P : F
  x : Nat
  y : Nat
  A : F
  B : F
  C : F
  hx : x < o
  hy : y < o
  fx : (P.ex.inst x).obj ≤ o
  fy : (afterPair P x y).obj ≤ o
  eq : afterPair P x y = (A.conj B).conj C

def Pair.body (p : Pair o) := p.P.ex.ex

def Pair.tree (p : Pair o) (i g : Term n) :=
  twoObjects p.P p.x p.y i g
    (three (formula i 0 p.A) (formula i 0 p.B) (formula i 0 p.C) (pairCtx p.P p.x p.y i g))

def Pair.check (p : Pair o) (rules : ObjectRules q) (split : Includes splitRule q)
    (bound : Proof Δ (Internal.lower d (.numeral o)))
    (neg : Proof Δ (present g (tagTerm 8 (formula i 0 p.body))))
    (l : Proof Δ (present g (formula i 0 p.A)))
    (r : Proof Δ (present g (formula i 0 p.B)))
    (s : Proof Δ (present g (formula i 0 p.C))) :
    Proof Δ (Transfer.checked q d (p.tree i g) g) := by
  unfold Pair.body at neg
  rw [formula] at neg
  refine openBoth p.P p.x p.y rules p.hx p.hy p.fx p.fy bound neg ?_
  have fit := p.fy
  rw [p.eq,F.obj] at fit
  have a := width i _ (Nat.le_trans (Nat.le_max_left _ _) fit) bound
  have b := (mapTwo ObjectWalk.DiagonalRead.widthTest (.refl d)
    (compile (p.A.conj p.B) i).symmEq).eqTrans a
  rw [formula] at b
  refine threeCheck rules.cut split b (presentTail _ (presentTail _ l))
    (presentTail _ (presentTail _ r)) (presentTail _ (presentTail _ s)) ?_
  unfold pairCtx objectContext
  have e := p.eq
  unfold afterPair at e
  rw [e,formula,formula]
  exact presentHead _ _

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
