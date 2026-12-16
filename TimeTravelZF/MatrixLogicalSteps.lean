import TimeTravelZF.MatrixConjunction

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def valid (q : Program 3) (x y m r i j a b : Term n) :=
  rawAt q (entry a b r (key x y m)) (triple i j a b)

structure Room (Δ : List (Formula n)) (x y m r i j a b : Term n)
    extends Position Δ x y m r i j where
  fit : Proof Δ (Internal.lower r (.binary .pairCode a b))

variable {m i j c : Term n}

def Room.root (x y a b : Term n) :
    Room Δ x y (.binary .pairCode a b) (.binary .pairCode a b) x y a b :=
  ⟨initial _ _ _,withinSelf _⟩

def finish (h : Proof Δ (valid q x y (.binary .pairCode a b) (.binary .pairCode a b) x y a b)) :
    Proof Δ (certified q x y a b) :=
  transport (mapOne lowerCode (start x y a b)) (.refl _) h

def Room.child (room : Room Δ x y m r i j a b)
    (lt : Proof Δ (Internal.lower (.binary .pairCode a b) (.unary .succ (.binary .pairCode c d)))) :
    Room Δ x y m r i j c d :=
  ⟨room.toPosition,extendBound room.fit (withinPrev lt)⟩

def Room.binder (room : Room Δ x y m r i j (existsCode a) (existsCode b)) :
    Room Δ x y m (.unary .pred r) (.unary .succ i) (.unary .succ j) a b := by
  have lt := extendBound room.fit (smaller (bodySmaller _ _) (bodySmaller _ _))
  have live := positiveOf (extendBound lt (incBound (fitOfGap (zeroAdd _))))
  exact ⟨descend room.toPosition live,prevAllowance lt⟩

def negStep (h : Paths q) (room : Room Δ x y m r i j (negCode a) (negCode b))
    (child : Room Δ x y m r i j b a → Proof Δ (valid q x y m r i j b a)) :
    Proof Δ (valid q x y m r i j (negCode a) (negCode b)) := by
  have sub := room.child (reversed (bodySmaller _ _) (bodySmaller _ _))
  exact transport (mapOne lowerCode (atNeg room.toPosition a b room.fit)) (.refl _)
    (negative h (child sub))

def joinStep (h : Paths q) (room : Room Δ x y m r i j (sourceJoin a b) (sourceJoin c d))
    (left : Room Δ x y m r i j a c → Proof Δ (valid q x y m r i j a c))
    (right : Room Δ x y m r i j b d → Proof Δ (valid q x y m r i j b d)) :
    Proof Δ (valid q x y m r i j (sourceJoin a b) (sourceJoin c d)) := by
  have l := room.child (smaller (leftSmaller _ _ _) (leftSmaller _ _ _))
  have u := room.child (smaller (rightSmaller _ _ _) (rightSmaller _ _ _))
  exact transport (mapOne lowerCode (atJoin room.toPosition a c b d room.fit)) (.refl _)
    (conjunction h (left l) (right u))

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
