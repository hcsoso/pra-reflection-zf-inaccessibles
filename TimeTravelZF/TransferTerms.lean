import TimeTravelZF.PureDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Transfer
open Script.Scan Lowering Single ZF.Bisimulation
open Source.Schema (prepend offset selectP relationP atSlots compareWith)
open Raise (Bound plus)

variable {s t p c : Program 2} {extra : Program 3} {m i j : Nat}
variable {xs : Fin 2 → Term n} {x y a b g d : Term n}

def translatedSlots (s : Program 2) (sc : Proof Δ (fitsAt d a))
    (e : Proof Δ (.eq (.app p xs) a)) :
    Proof Δ (.eq (.app (atSlots s (Source.Schema.translated p)) xs) (Pure.image (atMap s a))) :=
  (slotsEq s (unaryComp (Source.translate templates) _ xs e)).eqTrans
    (Pure.renameFormula s .zero sc).symmEq

def embedSlots (s : Program 2) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app p xs) a)) :
    Proof Δ (.eq (.app (TriggerKeys.embedCode.apply₁ (atSlots s (Source.Schema.translated p))) xs)
      (rendered (atMap s a))) :=
  (unaryComp TriggerKeys.embedCode _ xs (translatedSlots s sc e)).eqTrans (renderOpen _).symmEq

def arg (i r : Nat) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app (Source.Family.arg i r).p xs) (rendered (atMap (selectP i r) a))) :=
  embedSlots (selectP i r) sc e

def pair (i j r : Nat) (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a)) :
    Proof Δ (.eq (.app (Source.Family.pairP i j r).p xs) (rendered (atMap (relationP i j r) a))) :=
  embedSlots (relationP i j r) sc e

def transfer (extra : Program 3) (order : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1))
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (ctx : Proof Δ (.eq (.app c xs) g)) (eq : Proof Δ (present g (Compare.same .one .zero)))
    (pos : Proof Δ (present g (.app (Source.Family.arg i 4).p xs)))
    (neg : Proof Δ (present g (tagTerm 8 (.app (Source.Family.arg j 4).p xs)))) :
    Proof Δ (rawAt (Clauses.checker extra)
      (.app (Source.Schema.transfer i j 4 (.proj 0) c) xs) g) :=
  selection extra order sc e ctx eq (memTransport (.refl _) (arg i 4 sc e).symmEq pos)
    (memTransport (.refl _) (mapTwo .nodeCode (.refl _) (arg j 4 sc e).symmEq) neg)

def changeInput (extra : Program 3)
    (sc : Proof Δ (fitsAt d a)) (e : Proof Δ (.eq (.app (.proj 0) xs) a))
    (ctx : Proof Δ (.eq (.app c xs) g)) (eq : Proof Δ (present g (Compare.same .one .zero)))
    (pos : Proof Δ (present g (.app (Source.Family.pairP 1 2 6).p xs)))
    (neg : Proof Δ (present g (tagTerm 8 (.app (Source.Family.pairP 0 2 6).p xs)))) :
    Proof Δ (rawAt (Clauses.checker extra)
      (.app (compareWith Source.Matrix.matrixP (atSlots (relationP 1 2 6) (.proj 0))
        (atSlots (relationP 0 2 6) (.proj 0)) c 1 0) xs) g) :=
  relation extra sc e ctx eq (memTransport (.refl _) (pair 1 2 6 sc e).symmEq pos)
    (memTransport (.refl _) (mapTwo .nodeCode (.refl _) (pair 0 2 6 sc e).symmEq) neg)

end TreeScan.Transfer
end TimeTravelZF.Aux.Replay.Numeric.Internal
