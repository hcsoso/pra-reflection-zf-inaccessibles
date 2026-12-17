import TimeTravelZF.TripAgreementWidthOrient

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

open Source.Schema (relationP selectP atSlots)
open Match.Width (aligned mapped)
open Match.Width.Clause (atomic)

def pairWidth {i j m : Nat} (l : i ≤ m) (r : j ≤ m+1) (sc : Proof Δ (fitsAt k a))
    (room : Proof Δ (Internal.lower d (Raise.plus k m))) :
    Fit Δ (args a b) d (Source.Family.pairP i j (m+2)).p :=
  recodeForm (Transfer.pair i j (m+2) sc
    (show Proof Δ (.eq (.app (.proj 0) (args a b)) a) from .equation (.proj 0 _)))
    (render (widen (Raise.scope (relationSlots l r) .zero sc) room))

def changeInput (G : Program 2) (sc : Proof Δ (fitsAt k a))
    (room : Proof Δ (Internal.lower d (Raise.plus k 4))) :
    OK Δ (args a b) d (Source.Schema.compareWith Source.Matrix.matrixP
      (atSlots (relationP 1 2 6) (.proj 0)) (atSlots (relationP 0 2 6) (.proj 0)) G 1 0) :=
  movePair (Match.Width.mapped (aligned atomic)) (relationP 1 2 6) (relationP 0 2 6) G
    (Align.relationTail 1 0 2 6)
    (Align.prependHead (selectP 2 6) 1 0 (.inl ⟨rfl,rfl⟩) _ _) sc
    (widen (Raise.scope (relationSlots (m := 4) (by decide) (by decide)) .zero sc) room)
    (widen (Raise.scope (relationSlots (m := 4) (by decide) (by decide)) .zero sc) room)
    (extendBound room (extendBound (Raise.pad k 4) (Raise.numeralLe 2 4 (by decide))))

end Compiler.Selection
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
