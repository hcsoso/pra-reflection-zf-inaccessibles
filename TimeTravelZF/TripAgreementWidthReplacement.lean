import TimeTravelZF.TripAgreementWidthFilter

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace WidthScan

namespace Compiler.Replacement
open Lowering ZF.Bisimulation
open Source.Family (pairP uniqueP functionalP outputP hitP boundP filterP)
open Compiler.Selection (Fit OK conj imp neg bind quote flipAt weakenAt branchAt)
open Replace
local notation "C" => Source.Matrix.cons
variable {U V P Q G : Program 2} {xs : Fin 2 → Term n}

open Source.Family (thirdCode fourthCode)

def principalWidth (h : Level Δ a k (.unary .succ d) 0) :
    Fit Δ (Replace.inputs a b) d principal := by
  have unique : Fit Δ (Replace.inputs a b) (.unary .succ (.unary .succ d)) (uniqueP 1 3).p :=
    allAt (imp (h.next.next.pair 2 0) (h.next.next.fixed (sameAt 0 1)))
  have functor : Fit Δ (Replace.inputs a b) d (functionalP 0 1).p :=
    allAt (imp (h.fixed (belongsAt 0 1)) (bind (conj (h.next.pair 1 0) unique)))
  have output : Fit Δ (Replace.inputs a b) (.unary .succ (.unary .succ d)) (outputP 0 2 3).p :=
    bind (conj (h.next.next.fixed (belongsAt 0 3)) (h.next.next.pair 0 1))
  have image : Fit Δ (Replace.inputs a b) (.unary .succ d) (Source.Family.imageP 0 1).p :=
    allAt (iffAt (h.next.fixed (belongsAt 0 1)) output)
  exact conj functor (neg (bind image))

def startWidth (h : Level Δ a k (.unary .succ d) 0) (child : OK Δ (Replace.inputs a b) (.unary .succ d) P) :
    OK Δ (Replace.inputs a b) d (startProgram P) := by
  let x := (functionalP 0 1).p
  let y := (Source.Family.imageP 0 1).ex.neg.p
  exact flipAt Replace.root (principalWidth h) (Emit.unpackAt x y afterFlip
    (weakenAt (C x (C y afterFlip)) (collectWidth h child)))

def comparisonWidth (h : Level Δ a k d 1) :
    OK Δ (Replace.inputs a b) d (Source.Family.compareStep Source.allOutputs thirdCode).p :=
  compareWidth h (outputs h.next)

def base : Base 8 Source.replacementBase := by
  intro m Γ d k a sc
  have h := initialLevel d sc
  exact startWidth h (filterWidth h (comparisonWidth h.next) (filterChild d sc))

end Compiler.Replacement

namespace Compiler

def verifiedBases : Bases := Match.Width.Clause.remaining Replacement.base

def rootWidth (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (valid (.unary (Source.compileWith Source.sourceBuilder) p) .zero) :=
  refutation verifiedBases.allRows p ok

end Compiler

end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
