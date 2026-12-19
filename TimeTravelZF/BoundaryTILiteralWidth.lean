import TimeTravelZF.BoundaryTILiteralRule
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
open TreeScan.Travel TreeScan.Travel.Agreement
open ObjectWalk ProofTree.Depth
open ObjectWalk.DiagonalRead (ones getMark)
variable {u d : Term n}

def scope {o : Nat} {r : Term n} (H : Slots Δ r u o) (i : Term n) (depth : Nat)
    (A : F) (fits : A.obj ≤ o) (room : Proof Δ (Internal.lower r (formula i depth A))) :
    Proof Δ (ObjectWalk.check (formula i depth A) r (formula i depth A) r u) := by
  cases A <;> simp only [F.obj] at fits
  case eq a b => exact makePair 0 (by decide) r (H.read a (by omega)) (H.read b (by omega))
  case mem a b => exact makePair 1 (by decide) r (H.read a (by omega)) (H.read b (by omega))
  case prec a b => exact makePair 2 (by decide) r (H.read a (by omega)) (H.read b (by omega))
  case roof a => exact makeSingle 3 (by decide) (by decide) r (H.read a fits)
  case bank a => exact makeSingle 4 (by decide) (by decide) r (H.read a fits)
  case row e a => exact makeRow (term depth i e) (term depth i e) r (H.read a fits)
  case numEq => exact makeNumberAtom 6 (by decide) (by decide) _ _ _ _ _
  case lt => exact makeNumberAtom 7 (by decide) (by decide) _ _ _ _ _
  case neg A =>
    rw [formula] at room ⊢
    exact makeNeg room room (scope H i depth A fits (withinPrev (extendBound room (bodySmaller _ _))))
  case conj A B =>
    rw [formula] at room ⊢
    exact makeBoth room room
      (scope H i depth A (by omega) (withinPrev (extendBound room (leftSmaller _ _ _))))
      (scope H i depth B (by omega) (withinPrev (extendBound room (rightSmaller _ _ _))))
  case ex A =>
    rw [formula] at room ⊢
    have lt := extendBound room (bodySmaller _ _)
    exact makeObject room room (scope (H.bind lt) i depth A (by omega) (Birth.predLower lt))
  case exN A =>
    rw [formula] at room ⊢
    exact makeNumber room room (scope H i (depth+1) A fits (withinPrev (extendBound room (bodySmaller _ _))))
termination_by structural A

def width {o : Nat} (i : Term n) (A : F) (fit : A.obj ≤ o)
    (bound : Proof Δ (Internal.lower d (.numeral o))) :
    Proof Δ (DiagonalRead.accepts d (.unary (bodyCode A) i)) := by
  refine (mapTwo DiagonalRead.widthTest (.refl d) (compile A i)).eqTrans ?_
  refine DiagonalRead.write (scope (beginSlots _ Joint.probe (ones d) ?_) i 0 A fit (withinSelf _))
  intro j hj
  have e := (getMark (extendBound bound (Raise.numeralLe (j+1) o hj))).symmEq
  exact Occurrence.transport e e Joint.probeOne

end TimeTravelZF.Inaccessible.Induction.Transfer.Literal
