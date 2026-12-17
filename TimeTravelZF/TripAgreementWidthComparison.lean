import TimeTravelZF.TripAgreementWidthDirections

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

def compareWidth (l : Fit Δ xs (.unary .succ d) Source.Family.lhs.p)
    (r : Fit Δ xs (.unary .succ d) Source.Family.rhs.p)
    (left : OK Δ xs (.unary .succ d) P) (right : OK Δ xs (.unary .succ d) Q) :
    OK Δ xs d (Witness.compareWith P Q) := by
  have pos : OK Δ xs d (Witness.test (Witness.direction Source.Family.lhs.p Source.Family.rhs.p P)
      (Witness.direction Source.Family.rhs.p Source.Family.lhs.p Q)) :=
    Emit.witnessAt comparisonP.neg.p Source.Family.challengeCode.p
      (branchAt Witness.position (imp l r) (imp r l) (direction l r left) (direction r l right))
  have top : Fit Δ xs d comparisonP.neg.ex.p := bind (neg (conj (imp l r) (imp r l)))
  exact flipAt Witness.premises top (weakenAt (C comparisonP.neg.ex.p Witness.premises) pos)

def more {m : Nat} (h : Proof Δ (Internal.lower d (Raise.plus k m))) :
    Proof Δ (Internal.lower (.unary .succ d) (Raise.plus k (m+1))) :=
  replaceBound (.refl _) (addSucc k (.numeral m)).symmEq (incBound h)

def comparison (M : Mapped) : SeparationComparison := by
  intro m Γ d k a sc
  have bound : Proof Γ (Internal.lower (plus d k) k) := fitOfGap (addComm k d)
  have fit := liveEq (mapTwo scopedZF (Raise.addBump k 1) (.refl _)) sc
  have first : Proof Γ (Internal.lower (.unary .succ (plus d k)) (Raise.plus (.unary .succ k) 0)) :=
    replaceBound (.refl _) (addZero _).symmEq (incBound bound)
  have room := more (more first)
  have base : Proof Γ (Internal.lower (plus d k) .zero) := fitOfGap (zeroAdd _)
  have slots : Proof Γ (Internal.lower (.unary .succ (.unary .succ (.unary .succ (plus d k)))) (.numeral 3)) := incBound (incBound (incBound base))
  have h := tests (b := k) M fit (more room) (incBound slots)
  have l : Fit Γ (args a k) (.unary .succ (.unary .succ (.unary .succ (plus d k)))) Source.Family.lhs.p :=
    quote (belongsAt 0 1) (by decide) slots
  have r : Fit Γ (args a k) (.unary .succ (.unary .succ (.unary .succ (plus d k)))) Source.Family.rhs.p :=
    conj (quote (belongsAt 0 2) (by decide) slots) (argument (by decide) fit room)
  exact compareWidth l r (forward h) (reverse h)

def base (M : Mapped) : Base 7 Source.Family.separationBase :=
  separationBody (comparison M)

end Compiler.Selection
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
