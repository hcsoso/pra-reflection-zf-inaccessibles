import TimeTravelZF.BoundaryRowBank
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

namespace Prefix
variable {P Q Y Z : Term n}

open Travel.Agreement.ProofTree.Depth.Ledger (bank)

/-- On the final board for index j, recover the first insert and the
successor link at any requested position i+1 up through j. -/
def chainAt (k : Nat) (M p b x L j i : Term n) :=
  let P := pagesAt k M p b x i
  let B := boardAt k M p b x i
  let u := point k b i
  let next := Term.unary .succ i
  Formula.conj (aligned (tags L j) (pagesAt k M p b x j))
    (.conj (atStage k M p b x L j x (point k b .zero)
      (stamp k M p b x) (size p) (label .zero) b)
      (.imp (Internal.lower j next)
        (.conj (atStage k M p b x L j u (point k b next)
          (stamp k M P B u) (size P) (label next) B)
          (earlier k M p b x u j))))

def chainProof (M j i : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (chainAt k M p b x L j i) := by
  let lt := Internal.lower j (.unary .succ i)
  have firstHit := retain hx (fitOfGap (zeroAdd j)) (initialLink M hx al)
  have hx' := PRA.under lt hx
  exact .conjIntro (matchesAt M j hx al) (.conjIntro firstHit (.impIntro (.conjIntro
    (retain hx' assumeEq (successorLink M i hx' (PRA.under lt al))) (strict M p hx' assumeEq))))

def supplied (k : Nat) (rest : Program 3) (p j i : Term n) :=
  let g := SourceBudget.input k p
  let row := here k (SourceBudget.leading rest) g .one
  let b := debit row.board
  let M := (header g).budget
  let x := Term.numeral (n := n) k
  let N := amount (.unary (SourceBudget.fuel k) p)
  let L := pad labels 5
  Formula.conj (supply k rest p j)
    (.conj (chainAt k M row.log b x L j i)
    (.conj (atStage k M row.log b x L j (.numeral (k+1)) (.numeral (k+2))
      (iDot k N) two bank (before k N))
      (mem (down (boardAt k M row.log b x j)) (pair (point k b j) (.numeral (k+2))))))

def atLive (k : Nat) (rest : Program 3) (p j i : Term n) :
    Proof Δ (supplied k rest p j i) := by
  have old := (liveFacts (Δ := Δ) k rest p).debit
  have al := alignLive (Δ := Δ) k rest p
  have page := pageLive (Δ := Δ) k rest p
  exact .conjIntro (atCut k rest p j) (.conjIntro (chainProof _ j i old.hx al)
    (.conjIntro (bankAfter _ j old al page) (toBank _ j old al page)))

def suppliedInPRA (k : Nat) (rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (supplied k rest (.var 2) (.var 1) (.var 0))))) :=
  .allIntro (.allIntro (.allIntro (atLive k rest _ _ _)))

end Prefix
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
