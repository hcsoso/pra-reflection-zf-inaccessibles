import TimeTravelZF.BoundaryMixedReuse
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

def post (k : Nat) (policy : Program 3) (g i p b : Term n) :=
  Formula.conj (pairResult k policy g (.unary .succ i))
    (.conj (pairResult k policy g (Ordinary.bump 2 i))
      (returned k policy g (Ordinary.bump 3 i) p b))

def retained (k : Nat) (policy : Program 3) (g i p b : Term n) :=
  Formula.conj (rights k policy g (.unary .succ i) p b (.numeral 12))
    (options k policy g i p b)

def retain (done : Proof Δ (post k policy (SourceBudget.input k a) i p b)) :
    Proof Δ (retained k policy (SourceBudget.input k a) i p b) := by
  have first := Proof.conjLeft done
  have right := Proof.conjLeft (Proof.conjRight done)
  have ret := Proof.conjRight (Proof.conjRight done)
  have saved := segmentRights first right ret
  have all : Proof Δ (finishedAt k policy (SourceBudget.input k a) i p b (.numeral 12)) :=
    .conjIntro first (.conjIntro right (.conjIntro ret saved))
  exact .conjIntro saved (optionsOf (L := .numeral 10) all)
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
