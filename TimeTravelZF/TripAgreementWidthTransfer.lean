import TimeTravelZF.TripAgreementWidthOpen

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler.Selection
open Lowering ZF.Bisimulation
open Source.Family (arg atom lhs rhs comparisonP rawLeft rawRight forwardCode reverseCode liftedReverse liftedForward reverseOpenCode)
open ObjectWalk.DiagonalRead (accepts)
open Witness (both implies)
local notation "C" => Source.Matrix.cons
variable {U V P Q G : Program 2} {xs : Fin 2 → Term n}

open Source.Schema (selectP atSlots)
open Transfer (atMap)

/-- The same matrix is called on two renamings of one source. The
scope premises use the actual ambient width of this occurrence. -/
def Mapped :=
  ∀ {m : Nat} {Γ : List (Formula m)} (S T : Program 2) (a k d : Term m),
    Align.Tail S T → Proof Γ (Align.head S T .one .zero .zero .zero) →
    Proof Γ (fitsAt k a) → Proof Γ (fitsAt d (atMap S a)) →
    Proof Γ (fitsAt d (atMap T a)) → Proof Γ (Internal.lower d (.numeral 2)) →
    Proof Γ (rawValid (Compare.output .one .zero (atMap S a) (atMap T a)) d)

def movePair (M : Mapped) (S T G : Program 2) (tail : Align.Tail S T)
    (head : Proof Δ (Align.head S T .one .zero .zero .zero))
    (sc : Proof Δ (fitsAt k a)) (l : Proof Δ (fitsAt d (atMap S a)))
    (r : Proof Δ (fitsAt d (atMap T a))) (live : Proof Δ (Internal.lower d (.numeral 2))) :
    OK Δ (args a b) d (Source.Schema.compareWith Source.Matrix.matrixP
      (atSlots S (.proj 0)) (atSlots T (.proj 0)) G 1 0) := by
  have e : Proof Δ (.eq (.app (.proj 0) (args a b)) a) := .equation (.proj 0 _)
  have eq := binaryComp Source.Matrix.matrixP _ _ (args a b)
    (binaryComp .pairCode _ _ _ (Transfer.slotsEq S e) (Transfer.slotsEq T e))
    (Transfer.coords _)
  exact weaken eq G (M S T a k d tail head sc l r live)

def transfer (M : Mapped) {i j : Nat} (G : Program 2)
    (order : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1))
    (sc : Proof Δ (fitsAt k a)) (room : Proof Δ (Internal.lower d (Raise.plus k 3)))
    (live : Proof Δ (Internal.lower d (.numeral 2))) :
    OK Δ (args a b) d (Source.Schema.transfer i j 4 (.proj 0) G) :=
  movePair M (selectP i 4) (selectP j 4) G (Align.selectTail i j 4)
    (Align.prependHead (Source.Schema.offset 4) i j order _ _) sc
    (widen (Raise.scope (selectSlots (m := 3) (by omega)) .zero sc) room)
    (widen (Raise.scope (selectSlots (m := 3) (by omega)) .zero sc) room) live

end Compiler.Selection
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
