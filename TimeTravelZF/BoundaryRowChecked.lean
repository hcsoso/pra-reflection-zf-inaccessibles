import TimeTravelZF.BoundaryRowReadback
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

namespace Check
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open Travel.Birth (count boundedEdge diagram)
open Ledger.Seal

def lowerReply (L s a j i : Term n) :=
  let pt := Row.selected i (trace a j)
  let z := prefixPayload a j i
  Formula.imp (Internal.lower j (.unary .succ i))
    (.conj (.eq pt (.binary .add a i))
    (.conj (membership L s pt (.binary .add a j) z)
    (.conj (.eq (Row.level z) i) (rowAnswer L s pt z j))))

def answerLower (M j i : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (lowerReply (tags L j) (view k (boardAt k M p b x j)) (width k b) j i) := by
  let lt := Internal.lower j (.unary .succ i)
  have hx' := PRA.under lt hx
  have row := rowAt .zero M j hx' (PRA.under lt al)
  have reply := chooseLower (physical .zero M p j hx') (diagonal .zero M p j hx') row
    (assumeEq : Proof (lt :: Δ) lt)
  have member := Proof.conjLeft reply
  exact .impIntro (.conjIntro (selected _ assumeEq) (.conjIntro member
    (.conjIntro (.conjRight reply) (extractRow row member))))

def bankReply (L s a j I : Term n) :=
  let u := Term.binary .add a j
  let z := bankPayload I a j
  Formula.conj (Ledger.tagged L s I Ledger.bank)
    (.conj (rowValue L s u (trace a j) j)
    (.conj (membership L s u I z)
    (.conj (.eq (Row.level z) j) (bankAnswer L s u z))))

def answerBank (M j : Term n) (old : Facts Δ k N b) (al : Proof Δ (aligned L p))
    (page : Proof Δ (Travel.slot p two (before k N))) :
    Proof Δ (bankReply (tags L j) (view k (boardAt k M p b (.numeral k) j))
      (width k b) j (.numeral (k+2))) := by
  have bank := bankAfter M j old al page
  have tag := linkTag .zero bank
  have row := rowAt .zero M j old.hx al
  have less := edge .zero (active (success M p j old.hx))
    (.conjLeft (.conjRight bank)) (toBank M j old al page)
  have member := intoBank tag less row
  exact .conjIntro tag (.conjIntro row (.conjIntro member
    (.conjIntro (bankLevel _ _ _) (extractBank tag member))))

def checked (k : Nat) (rest : Program 3) (p j i : Term n) :=
  let g := SourceBudget.input k p
  let row := here k (SourceBudget.leading rest) g .one
  let b := debit row.board
  let M := (header g).budget
  let x := Term.numeral (n := n) k
  let L := tags (pad labels 5) j
  let B := boardAt k M row.log b x j
  let s := view k B
  Formula.conj (supplied k rest p j i)
    (.conj (Identity.state k (pagesAt k M row.log b x j) B)
    (.conj (Ledger.Floyd.physical s)
    (.conj (bankReply L s (width k b) j (.numeral (k+2)))
      (lowerReply L s (width k b) j i))))

def verify (k : Nat) (rest : Program 3) (p j i : Term n) :
    Proof Δ (checked k rest p j i) := by
  let g := SourceBudget.input k p
  let M := (header g).budget
  have old := (liveFacts (Δ := Δ) k rest p).debit
  have al := alignLive (Δ := Δ) k rest p
  have page := pageLive (Δ := Δ) k rest p
  have state := Identity.checked (validRoot k _ _) (SourceBudget.firstCheck (Δ := Δ) k rest p)
  exact .conjIntro (atLive k rest p j i)
    (.conjIntro (afterDraw M j old.hx (debitState state))
    (.conjIntro (physical .zero M _ j old.hx)
    (.conjIntro (answerBank M j old al page) (answerLower M j i old.hx al))))

def checkedInPRA (k : Nat) (rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (checked k rest (.var 2) (.var 1) (.var 0))))) :=
  .allIntro (.allIntro (.allIntro (verify k rest _ _ _)))

end Check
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
