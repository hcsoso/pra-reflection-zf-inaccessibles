import TimeTravelZF.BoundaryRowOpening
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

namespace Opening

/-- The stopping strategy has now emitted the bank, the reserve, the
leading roof and the requested row. The next command sees exactly the
registers used to validate the membership replies. -/
def played (k : Nat) (index : Program 1) (rest : Program 3) (p i : Term n) :=
  let pol := policyCode k index rest
  let g := SourceBudget.input k p
  let src := here k (SourceBudget.leading rest) g .one
  let j := Term.unary index p
  let dst := write k (header g) src (.numeral k) j
  let N := limit (.unary (SourceBudget.fuel k) p)
  Formula.conj (Inputs.passes (check k pol) two g)
    (.conj ((reduction k pol (SourceBudget.fuel k)).legalAt p (amount two))
    (.conj (alignedRun k pol N g two)
    (.conj (matchesRow (now k pol g two) dst)
    (.conj (.eq (trace k pol N g (amount two)) dst.tape)
    (.conj (aligned (Prefix.tags (pad labels 5) j) (now k pol g two).log)
      (Prefix.Check.checked k rest p j i))))))

def play (k : Nat) (index : Program 1) (rest : Program 3) (p i : Term n) :
    Proof Δ (played k index rest p i) := by
  let g := SourceBudget.input k p
  let pol := policyCode k index rest
  let j := Term.unary index p
  let src := here k (SourceBudget.leading rest) g .one
  let dst := write k (header g) src (.numeral k) j
  have ok := tests (Δ := Δ) k index rest p
  have run := reached ok
  have rows : Proof Δ (matchesRow (now k pol g two) dst) := decodeEq (result _ _ _ _)
  have tape := (Proof.conjRight run).eqTrans (lastTape rows)
  have al := Prefix.matchesAt (header g).budget j (liveFacts (Δ := Δ) k rest p).debit.hx
    (alignLive k rest p)
  exact .conjIntro ok (.conjIntro (legalFrom (atRoot ok)) (.conjIntro run
    (.conjIntro rows (.conjIntro tape (.conjIntro (BankSeed.rewrite (.conjLeft rows) al)
      (Prefix.Check.verify k rest p j i))))))

def playedInPRA (k : Nat) (index : Program 1) (rest : Program 3) : Proof (n := 0) []
    (.all (.all (played k index rest (.var 1) (.var 0)))) :=
  .allIntro (.allIntro (play _ _ _ _ _))

end Opening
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
