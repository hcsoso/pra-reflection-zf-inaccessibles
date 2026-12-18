import TimeTravelZF.BoundaryTripleRecall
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

open Generate Command

def lastRow (k : Nat) (cfg : Header n) (src : Row n) (x p b : Term n) :=
  leave k cfg (issue k cfg src x) p b

def fourMoves (k : Nat) (cfg : Header n) (src : Row n) (x p b : Term n) :
    Proof Δ (extendsBy src.tape (lastRow k cfg src x p b).tape (.numeral 4)) := by
  let a := level k (debit src.board) x
  let key := Series.handle k cfg.budget p b .zero 0
  let mark := Series.handle k cfg.budget p b .zero 1
  have base : Proof Δ (extendsBy src.tape src.tape .zero) :=
    .conjIntro (dropZero _) (addZero _).symmEq
  have first := extendTape (k := k) (act := .draw) (a := batch x a)
    (.refl (addMove k src.tape .draw (batch x a))) base
  let t := (issue k cfg src x).tape
  have second := extendTape (k := k) (act := .draw) (a := Series.batchAt .zero 2)
    (.refl (Series.tapeAt k t .zero 2)) first
  have third := extendTape (k := k) (act := .draw) (a := Series.batchAt .zero 2)
    (.refl (Series.tapeAt k (Series.tapeAt k t .zero 2) .zero 2)) second
  exact extendTape (k := k) (act := .travel) (a := addr key mark mark key)
    (.refl (lastRow k cfg src x p b).tape) third

def played (k : Nat) (cfg : Header n) (src : Row n) (x p b : Term n) :=
  let dst := lastRow k cfg src x p b
  Formula.conj (extendsBy src.tape dst.tape (.numeral 4))
    (.conj (.eq (.binary (game k).legal cfg.budget dst.tape) .one)
      (ready k cfg dst))

def playedOf (ok : Proof Δ (completed k cfg (issue k cfg src x) p b)) :
    Proof Δ (played k cfg src x p b) := by
  have last := Proof.conjRight (Proof.conjRight ok)
  exact .conjIntro (fourMoves k cfg src x p b)
    (.conjIntro (Permanent.legal (.conjLeft last)) last)
end Insertion
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
