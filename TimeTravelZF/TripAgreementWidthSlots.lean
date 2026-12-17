import TimeTravelZF.TripAgreementWidthBind

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler
open Lowering ZF.Bisimulation
open Source.Schema (prepend offset selectP relationP)
open ObjectWalk.DiagonalRead (accepts)

/-- At a positive index the tail receives the predecessor. This pays
for one extra slot in the tail map. At zero only the head is used. -/
def consume {S : Program 2} {j m : Nat} (head : j ≤ m) (tail : Raise.Bound S (m+1)) :
    Raise.Bound (prepend j S) m := by
  intro n Γ x b
  refine replaceBound (.refl _) (Align.prependEq j S x b).symmEq ?_
  refine Match.byFlag x ?_ ?_
  · have e : Proof (.eq x .zero :: Γ) (.eq x .zero) := assumeEq
    exact replaceBound (.refl _) ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans
      (zeroBranch _ _)).symmEq (extendBound (Raise.pad x m) (Raise.numeralLe j m head))
  · have e : Proof (.eq x (.unary .succ (.unary .pred x)) :: Γ)
        (.eq x (.unary .succ (.unary .pred x))) := assumeEq
    have w := (mapTwo .add e (.refl (.numeral m))).eqTrans
      ((succAdd _ _).eqTrans (addSucc (.unary .pred x) (.numeral m)).symmEq)
    exact replaceBound w.symmEq ((mapThree .ifZero e (.refl _) (.refl _)).eqTrans
      (succBranch _ _ _)).symmEq (tail _ b)

def selectSlots {j m : Nat} (head : j ≤ m) : Raise.Bound (selectP j (m+1)) m :=
  consume head (Transfer.offsetBound _)

def relationSlots {j l m : Nat} (first : j ≤ m) (second : l ≤ m+1) :
    Raise.Bound (relationP j l (m+2)) m :=
  consume first (selectSlots second)

def holeWidth {xs : Fin 2 → Term n} {j m : Nat} (head : j ≤ m)
    (sc : Proof Δ (fitsAt k a)) (env : Proof Δ (.eq (.app (.proj 0) xs) a))
    (room : Proof Δ (Internal.lower d (Raise.plus k m))) :
    Proof Δ (accepts d (.app (TriggerKeys.embedCode.apply₁
      (Source.Skeleton.hole Separate.seed j m)) xs)) := by
  have fit := widen (Raise.scope (selectSlots head) .zero sc) room
  exact ObjectWalk.DiagonalRead.compile
    (Track.Batch.renderedPresentation fit (Separate.filled j m sc env))

end Compiler
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
