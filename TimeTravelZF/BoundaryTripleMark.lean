import TimeTravelZF.BoundaryTripleDraw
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

def middle (k : Nat) (N p b x : Term n) := width k (base k N p b x)
def last (k : Nat) (N p b x a : Term n) := width k (firstRoof k N p b x a)

def middleEq (k : Nat) (N p b x : Term n) :
    Proof Δ (.eq (middle k N p b x) (.unary .succ (width k b))) :=
  widthAfter k N p b .zero (level k b x) .zero _

def lastEq (k : Nat) (N p b x a : Term n) :
    Proof Δ (.eq (last k N p b x a) (.unary .succ (middle k N p b x))) :=
  widthAfter k N (firstLog p b) (base k N p b x) .one a .one _

def lengthEq (k : Nat) (N p b x a : Term n) :
    Proof Δ (.eq (width k (board k N p b x a)) (.unary .succ (last k N p b x a))) :=
  widthAfter k N (secondLog k N p b x) (firstRoof k N p b x a) .one a .one _

def both (N p : Term n) (same : Proof Δ (.eq (level k b x) a)) :
    let marks := companions (board k N p b x a)
    let s := middle k N p b x
    Proof Δ (.conj (mem marks (pair (width k b) s)) (mem marks (pair s (last k N p b x a)))) := by
  let u := base k N p b x
  let v := firstRoof k N p b x a
  let q := secondLog k N p b x
  have first := (bornLevel (Δ := Δ) k N p b .zero (level k b x) .zero
    (.binary (Machine.insertEdges k) b x)).eqTrans same
  have second := bornLevel (Δ := Δ) k N (firstLog p b) u .one a .one
    (.binary (Machine.upperEdges k) u a)
  have m := middleEq (Δ := Δ) k N p b x
  have l := lastEq (Δ := Δ) k N p b x a
  have ab := companion N (firstLog p b) (.binary (Machine.upperEdges k) u a) m first
  have bc := companion N q (.binary (Machine.upperEdges k) v a) l second
  have old := changeMem (marksAfter k N q v .one a .one (.binary (Machine.upperEdges k) v a))
    (catLeft _ ab)
  exact .conjIntro ((mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) m)).eqTrans old)
    ((mapTwo Lists.member (.refl _) (mapTwo .pairCode (.refl _) l)).eqTrans bc)

def marksInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all
      (let b := Term.var (n := 4) 1
       let x := Term.var (n := 4) 0
       let a := level k b x
       let marks := companions (board k (.var 3) (.var 2) b x a)
       let s := middle k (.var 3) (.var 2) b x
       Formula.conj (mem marks (pair (width k b) s))
         (mem marks (pair s (last k (.var 3) (.var 2) b x a)))))))) := by
  repeat apply Proof.allIntro
  exact both _ _ (.refl _)
end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
