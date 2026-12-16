import TimeTravelZF.SeparateBase

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

open Transfer (atMap)
open TriggerKeys (keepFirst)

def sharp {i m : Nat} (hi : i ≤ m) : Raise.Bound (selectP i (m+1)) m := by
  intro n Γ x b
  have eq := Align.prependIgnores i (Align.offsetIgnores (m+1)) (Γ := Γ) x b .zero
  refine Match.byFlag x ?_ ?_
  · have e : Proof (.eq x .zero :: Γ) (.eq x .zero) := assumeEq
    have t := (PRA.under _ eq).eqTrans ((mapTwo (selectP i (m+1)) e (.refl _)).eqTrans
      (Fusion.head i (m+1)))
    exact replaceBound (.refl _) t.symmEq (extendBound (Raise.pad x m) (Raise.numeralLe _ _ hi))
  · let y := Term.unary .pred x
    have e : Proof (.eq x (.unary .succ y) :: Γ) (.eq x (.unary .succ y)) := assumeEq
    have t := (PRA.under _ eq).eqTrans ((mapTwo (selectP i (m+1)) e (.refl _)).eqTrans
      (Fusion.tail i (m+1) y))
    have l := (mapTwo .add e (.refl (.numeral m))).eqTrans
      ((succAdd _ _).eqTrans (addSucc _ _).symmEq)
    exact replaceBound l.symmEq t.symmEq (withinSelf _)

def keepEq (x : Term n) : Proof Δ (.eq (.binary keepFirst x .zero)
    (.ternary .ifZero x x (.unary .succ x))) := by
  let ys : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  have e : Proof Δ (.eq (.app (.proj 0) ys) x) := .equation (.proj 0 ys)
  exact ternaryComp .ifZero _ _ _ ys e e (unaryComp .succ _ ys e)

def keepHead : Proof Δ (.eq (.binary keepFirst .zero .zero) .zero) :=
  (keepEq .zero).eqTrans (zeroBranch _ _)

def keepSucc (x : Term n) : Proof Δ (.eq (.binary keepFirst (.unary .succ x) .zero)
    (.unary .succ (.unary .succ x))) :=
  (keepEq _).eqTrans (succBranch _ _ _)

def underFirst (m : Nat) : Fusion.Scheme :=
  Fusion.selectScheme 0 (m+1) 0 (m+2) keepFirst 0 0
    ((Rename.underZero _ _ _).eqTrans keepHead) (by
      intro n Γ x
      have e := addSucc (Δ := Γ) x (.numeral m)
      exact (Rename.underZero _ _ _).eqTrans
        ((mapTwo keepFirst e (.refl _)).eqTrans ((keepSucc _).eqTrans
          ((mapOne .succ e.symmEq).eqTrans (addSucc x _).symmEq))))

def chosen (a : Term n) := atMap (selectP 0 3) a
def predicate (a : Term n) :=
  sourceJoin (joinCode 1 .zero (.numeral 2)) (Pure.image (chosen a))

def shiftedHole (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (Rename.entry keepFirst (Pure.image (chosen a)) (predicate a)
      (Rename.key (predicate a) .zero)) (Pure.image (atMap (selectP 0 4) a))) := by
  let z := chosen a
  let t := predicate a
  have room : Pure.Sync Δ z z (Rename.key z .zero) t (Rename.key t .zero) :=
    ⟨Rename.initial _ _,(Rename.initial t .zero).below (rightSmaller _ _ _),
      (Compare.zeroDepth z).eqTrans (Compare.zeroDepth t).symmEq,
      (pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq⟩
  have e := Pure.uniform keepFirst room (Raise.scope (sharp (i := 0) (m := 2) (by decide)) .zero sc)
  exact e.symmEq.eqTrans (mapOne (Source.translate templates)
    ((Rename.launch keepFirst z .zero).symmEq.eqTrans (Fusion.full (underFirst 2) rfl sc)))

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
