import TimeTravelZF.BoundaryBlockProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Zero.PR Script.Scan

structure Pairing where
  old : Program 1
  draw : Program 3
  trip : Program 3
  initial : Program 1
  move : Program 3

namespace Pairing
variable (C : Pairing)

def op := Program.Replay.advance C.draw C.trip
def driver := machine C.old C.draw C.trip
def first (N : Term n) := Term.unary .succ (.unary C.old N)
def second (N p : Term n) :=
  Term.ternary C.move (seedMove [.roof 0,.roof 0] N p)
    (.unary .succ (.unary C.initial (.unary .succ N))) (.unary .succ N)

def left (f : Program 3) (N p i : Term n) := previous (row (C.driver f) N p i)
def right (f : Program 3) (N p i : Term n) :=
  state C.initial C.move (.unary .succ N) (tapeAt (C.driver f) N p i)

def next (N x a : Term n) := Term.ternary C.op N x a
def after (N x y a : Term n) :=
  block C.move (.unary .succ N) y (.binary chunkCode (.unary .pred x) a)

def initialLeft (f : Program 3) (N p : Term n) :
    Proof Δ (.eq (C.left f N p .zero) (C.first N)) := by
  let l := [Birth.roof 0,.roof 0]
  have e := (baseRow (Δ := Δ) (beginWith C.old l) (compose C.op Batch.extend chunkCode) f N p).eqTrans
    (beginEq C.old l N p)
  exact (mapOne .leftCode e).eqTrans (pairFields.left _ _)

def initialRight (f : Program 3) (N p : Term n) :
    Proof Δ (.eq (C.right f N p .zero) (C.second N p)) := by
  let l := [Birth.roof 0,.roof 0]
  have e := (baseRow (Δ := Δ) (beginWith C.old l) (compose C.op Batch.extend chunkCode) f N p).eqTrans
    (beginEq C.old l N p)
  have eq := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  exact (mapTwo (Machine.replay C.initial C.move) eq (.refl _)).eqTrans
    ((push C.initial C.move _ _ _).eqTrans
      (mapThree C.move (.refl _) (empty C.initial C.move N) (.refl _)))

def localLeft (f : Program 3) (N p i : Term n) :
    Proof Δ (.eq (C.left f N p (.unary .succ i))
      (C.next N (C.left f N p i) (.ternary f N p i))) := by
  let l := [Birth.roof 0,.roof 0]
  let s := row (C.driver f) N p i
  have e := (stepRow (Δ := Δ) (beginWith C.old l) (compose C.op Batch.extend chunkCode) f N p i).eqTrans
    (combineEq C.op chunkCode N s (.ternary f N p i))
  exact (mapOne .leftCode e).eqTrans (pairFields.left _ _)

def localRight (f : Program 3) (N p i : Term n) :
    Proof Δ (.eq (C.right f N p (.unary .succ i))
      (C.after N (C.left f N p i) (C.right f N p i) (.ternary f N p i))) := by
  let l := [Birth.roof 0,.roof 0]
  let s := row (C.driver f) N p i
  have e := (stepRow (Δ := Δ) (beginWith C.old l) (compose C.op Batch.extend chunkCode) f N p i).eqTrans
    (combineEq C.op chunkCode N s (.ternary f N p i))
  have eq := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  exact (mapTwo (Machine.replay C.initial C.move) eq (.refl _)).eqTrans
    (glueBlock C.initial C.move _ _ (.conjLeft (chunk _ _)))

def absorbs : Absorbs C.op := absorbIf _

def previousLive {x a : Term n} (h : Proof Δ (nonzeroTerm (C.next N x a))) :
    Proof Δ (nonzeroTerm x) :=
  .impIntro (.impElim (PRA.under _ h) ((mapThree C.op (.refl N) assumeEq (.refl a)).eqTrans
    (C.absorbs N a)))

end Pairing

end TimeTravelZF.Inaccessible.Deduction
