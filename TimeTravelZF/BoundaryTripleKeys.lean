import TimeTravelZF.BoundaryTripleMark
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

variable {cfg : Header n} {src dst : Row n}

namespace Insertion

def insertDot (k : Nat) (N p b x : Term n) :=
  record N p (width k b) (level k b x) .zero
def middleDot (k : Nat) (N p b x a : Term n) :=
  record N (firstLog p b) (middle k N p b x) a .one
def endDot (k : Nat) (N p b x a : Term n) :=
  record N (secondLog k N p b x) (last k N p b x a) a .one

def insertHit (k : Nat) (N p b x : Term n) :
    Proof Δ (Return.ordinary k (base k N p b x) (width k b) (insertDot k N p b x)) :=
  born k N p b .zero (level k b x) .zero _

def middleHit (k : Nat) (N p b x a : Term n) :
    Proof Δ (Return.ordinary k (firstRoof k N p b x a) (middle k N p b x)
      (middleDot k N p b x a)) :=
  born k N (firstLog p b) (base k N p b x) .one a .one _

def endHit (k : Nat) (N p b x a : Term n) :
    Proof Δ (Return.ordinary k (board k N p b x a) (last k N p b x a)
      (endDot k N p b x a)) :=
  born k N (secondLog k N p b x) (firstRoof k N p b x a) .one a .one _

def beforeMiddle (k : Nat) (N p b x : Term n) :
    Proof Δ (Internal.lower (middle k N p b x) (.unary .succ (width k b))) :=
  replaceBound (middleEq k N p b x).symmEq (.refl _) (withinSelf _)

def beforeLast (k : Nat) (N p b x a : Term n) :
    Proof Δ (Internal.lower (last k N p b x a) (.unary .succ (middle k N p b x))) :=
  replaceBound (lastEq k N p b x a).symmEq (.refl _) (withinSelf _)

def prevPage (k : Nat) (N p b x a : Term n) :
    Proof Δ (Travel.slot (log k N p b x a) (Return.tick (middleDot k N p b x a))
      (base k N p b x)) :=
  (mapTwo Lists.lookup (.refl _) (Return.tickEq _ _ _ _ _)).eqTrans
    (Travel.Birth.old (cell (firstRoof k N p b x a) .zero) (Series.pageLast _ _))

def endPage (k : Nat) (N p b x a : Term n) :
    Proof Δ (Travel.slot (log k N p b x a) (Return.tick (endDot k N p b x a))
      (firstRoof k N p b x a)) :=
  (mapTwo Lists.lookup (.refl _) (Return.tickEq _ _ _ _ _)).eqTrans (Series.pageLast _ _)
end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
