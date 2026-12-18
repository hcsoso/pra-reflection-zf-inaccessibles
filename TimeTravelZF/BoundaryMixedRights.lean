import TimeTravelZF.BoundaryMixedCopied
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

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Mixed

def rights (k : Nat) (policy : Program 3) (g i p b L : Term n) :=
  let N := (header g).budget
  let v := callerPage k N p b
  let q := callerFields k N p b
  let dst := now k policy g (Ordinary.bump 3 i)
  Formula.conj (copiedPair k N v q (now k policy g i) dst)
    (.conj (copiedPair k N v q (now k policy g (.unary .succ i)) dst)
    (.conj (.eq (remaining N q) (.unary .pred N))
      (Internal.lower (remaining N q) L)))

def rightsOf (left : Proof Δ (pairResult k policy g i))
    (right : Proof Δ (pairResult k policy g (.unary .succ i)))
    (ret : Proof Δ (returned k policy g (Ordinary.bump 2 i) p b))
    (budget : Proof Δ (Internal.lower (header g).budget (.unary .succ L))) :
    Proof Δ (rights k policy g i p b L) := by
  have first := keepPair right (newPair left)
  have second := newPair right
  have pos := positiveOf (extendBound budget (incBound (fitOfGap (zeroAdd L))))
  have eq := exactCredit k p b pos
  exact .conjIntro (copyPair (src := now k policy g i) ret first)
    (.conjIntro (copyPair (src := now k policy g (.unary .succ i)) ret second)
      (.conjIntro eq (replaceBound eq.symmEq (.refl _) (prevAllowance budget))))

def sourceFloor (k : Nat) (p : Term n) :
    Proof Δ (Internal.lower (header (SourceBudget.input k p)).budget (.numeral 13)) := by
  let t := SourceBudget.tree k p
  let c := Term.unary (SourceBudget.fuel k) p
  have eq := (readRoot (Δ := Δ) k c p).budget
  have cost := SourceBudget.fuelEq (Δ := Δ) k p
  have base := Ordinary.initial (Δ := Δ) (Travel.Funding.depth t) (Travel.Funding.demand t)
  have floor := Ordinary.liftBy 10 (fitOfGap (zeroAdd (Δ := Δ)
    (Ordinary.twice (Ordinary.twice (Travel.Funding.depth t)))))
  have le := replaceBound cost.symmEq (.refl _) (extendBound base floor)
  exact replaceBound eq.symmEq (.refl _) (Ordinary.liftBy 3 le)

def segmentRights (left : Proof Δ (pairResult k policy (SourceBudget.input k a) i))
    (right : Proof Δ (pairResult k policy (SourceBudget.input k a) (.unary .succ i)))
    (ret : Proof Δ (returned k policy (SourceBudget.input k a) (Ordinary.bump 2 i) p b)) :
    Proof Δ (rights k policy (SourceBudget.input k a) i p b (.numeral 12)) :=
  rightsOf left right ret (sourceFloor k a)
end Mixed
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
