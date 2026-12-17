import TimeTravelZF.TripAgreementWidthIdentify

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

open Source.Family (lookupCode sixthCode)
open Witness (rawMem)

def rejectWidth (h : Level Δ a k d 5) : OK Δ (Replace.inputs a b) d rejectHit := by
  have x : Fit Δ (Replace.inputs a b) d (rawMem 5) := h.fixed (.mem 0 5)
  have y : Fit Δ (Replace.inputs a b) d matchOutput := h.fixed (sameAt 3 0)
  exact openAt (G := tripleCtx) 0 testBody (h.live 0) (conj x y)
    (branchAt openedTest x y
      (Emit.clash (rawMem 5) (C (deny (rawMem 5)) openedTest) _ d)
      (keepAt unequal (C (deny matchOutput) openedTest) (Emit.clash matchOutput unequal _ d)))

def hitWidth (h : Level Δ a k d 4) (ok : OK Δ (Replace.inputs a b) (.unary .succ d) P) :
    OK Δ (Replace.inputs a b) d (hitProgram P) := by
  have y : Fit Δ (Replace.inputs a b) (.unary .succ d) matchOutput := h.next.fixed (sameAt 3 0)
  exact Emit.witnessAt hitBody lookupCode.p (Emit.unpackAt (rawMem 5) hitPair hitCtx
    (Emit.cutAt hitFacts y (weakenAt (C matchOutput hitFacts) (rejectWidth h.next))
      (weakenAt (C (deny matchOutput) hitFacts) ok)))

def lookupWidth (h : Level Δ a k d 4) (ok : OK Δ (Replace.inputs a b) d P) :
    OK Δ (Replace.inputs a b) d (lookupProgram P) := by
  have mem : Fit Δ (Replace.inputs a b) d (rawMem 5) := h.fixed (.mem 0 5)
  have hit : Fit Δ (Replace.inputs a b) d found :=
    bind (conj (h.next.fixed (.mem 0 5)) (h.next.pair 1 0))
  have ex : Fit Δ (Replace.inputs a b) d (fixed 10 fibre) := bind (h.next.pair 1 0)
  have empty : OK Δ (Replace.inputs a b) d (Source.Clause.openP fibre (constNat 2 2) emptyFibre
      (clashP newPair (C (deny newPair) emptyFibre))) :=
    openAt (G := emptyFibre) 2 fibre (h.live 2) (h.pair 0 2)
      (Emit.clash newPair (C (deny newPair) emptyFibre) _ d)
  have bad := conj ex (neg hit)
  exact openAt (G := sixthCode.p) 0 oldBody (h.live 0) (conj mem bad)
    (branchAt atInput mem bad
      (Emit.clash (rawMem 5) (C (deny (rawMem 5)) atInput) _ d)
      (branchAt failed ex (neg hit) empty (flipAt notMissing hit (weakenAt withHit ok))))

open Source.Family (fourthCode fifthCode fifthShift)

def changeWidth (h : Level Δ a k d 4) (ok : OK Δ (Replace.inputs a b) d P) :
    OK Δ (Replace.inputs a b) d (changeProgram P) :=
  Emit.cutAt chosenInput (h.pair 0 2) (weakenAt (C newPair chosenInput) ok)
    (Selection.changeInput (C (deny newPair) chosenInput) h.scope h.room)

def inputWidth (h : Level Δ a k d 2) (ok : OK Δ (Replace.inputs a b) (.unary .succ (.unary .succ d)) P) :
    OK Δ (Replace.inputs a b) d (inputProgram P) :=
  Emit.witnessAt inputBody fourthCode.p (Emit.unpackAt belongsInput pairInput inputCtx
    (weakenAt expandedInput (Selection.take 4 fifthCode.p fifthShift.p (changeWidth h.next.next ok))))

def outputs (h : Level Δ a k d 2) : OK Δ (Replace.inputs a b) d (Source.allOutputs fourthCode).p := by
  have atSix := h.next.next
  have atSeven := atSix.next
  exact inputWidth h (lookupWidth atSix (hitWidth atSix
    (functionalWidth atSeven (coincideWidth atSeven))))

end Compiler.Replacement
end WidthScan

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
