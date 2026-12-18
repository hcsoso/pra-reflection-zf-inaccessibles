import TimeTravelZF.BoundarySupplyLive
import TimeTravelZF.SquareArithmetic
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

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

variable {table : Term n}

def addBump (j : Nat) (x : Term n) :
    Proof Δ (.eq (.binary .add (.numeral j) x) (Ordinary.bump j x)) := by
  induction j with
  | zero => exact zeroAdd _
  | succ j ih => exact (succAdd (.numeral j) x).eqTrans (mapOne .succ ih)

def four (x : Term n) :
    Proof Δ (.eq (.binary .mul (.numeral 4) x) (Ordinary.twice (Ordinary.twice x))) := by
  have one := (succMul (Δ := Δ) .zero x).eqTrans
    ((mapTwo .add (zeroMul x) (.refl x)).eqTrans (zeroAdd _))
  have two := (succMul (.numeral 1) x).eqTrans (mapTwo .add one (.refl x))
  have three := (succMul (.numeral 2) x).eqTrans (mapTwo .add two (.refl x))
  exact (succMul (.numeral 3) x).eqTrans
    ((mapTwo .add three (.refl x)).eqTrans (addAssoc _ _ _))

def reserveEq (h : Term n) : Proof Δ (.eq (Funding.reserve h) (Ordinary.need h)) :=
  (mapTwo .add (.refl (.numeral 5)) (four h)).eqTrans (addBump 5 _)

def pageFuel (k : Nat) (u : Term n) :
    Proof Δ (.eq (fst (snd (snd (Prefix.Check.body k u)))) (Frame.fuel u)) :=
  mapOne .leftCode (rightField (pairFields.right _ _))

def localBound (k : Nat) (paid : Proof Δ (SourceBudget.funds N u l)) :
    Proof Δ (Internal.lower (fst (snd (snd (Prefix.Check.body k u)))) (Funding.cost l)) :=
  replaceBound (pageFuel k u).symmEq (reserveEq _).symmEq (.conjRight (.conjLeft paid))

/-- The saved premise belongs to the table of the program that issued the cut. -/
def recordAt (N table u j pc f l : Term n) :=
  Formula.conj (.eq (Travel.width u) (.unary .succ j))
    (.conj (Travel.slot table pc l)
    (.conj (Placement.part table (.unary .succ pc) l)
    (.conj (Internal.lower N (Funding.required f))
    (.conj (Internal.lower (fst (snd (snd u))) (Funding.cost l))
      (Internal.lower N (Funding.demand l))))))

def asZF (h : Proof Δ (recordAt N (Reindex.tableAt p) u j pc f l)) :
    Proof Δ (Denials.record N p u j pc f l) := h

def record (children : Placement.Children Δ table pc l r)
    (size : Proof Δ (.eq (width k u) (.unary .succ j)))
    (grade : Proof Δ (Internal.lower N (Funding.required f)))
    (paid : Proof Δ (SourceBudget.funds N u l)) :
    Proof Δ (recordAt N table (Prefix.Check.body k u) j pc f l) :=
  .conjIntro ((pageSize (pairFields.left _ _)).eqTrans size)
    (.conjIntro children.lookup (.conjIntro children.left
      (.conjIntro grade (.conjIntro (localBound k paid) (.conjRight paid)))))

def stored (k : Nat) (N table pc f l r p b i S t : Term n) (a : Nat) :=
  let x := Series.handle k N p b i a
  let z := Series.handle k N p b i (a+1)
  let u := Prefix.Check.body k (Series.body k N p b i (a+1))
  let v := roof (time k N p b i a) N (indices x)
  let w := roof (time k N p b i (a+1)) N (indices z)
  Formula.conj (recordAt N table u x pc f l)
    (.conj (Denials.live N (snapshot k S t) x z x v w u v f)
    (.conj (Placement.part table (.binary skipLeft pc l) r) (SourceBudget.funds N t r)))

def storePair {a : Nat}
    (site : Proof Δ (Placement.part table pc (cutCell f ctx l r)))
    (link : Proof Δ (ChoiceBatch.fresh k N p b i S t a))
    (grade : Proof Δ (Internal.lower N (Funding.required f)))
    (saved : Proof Δ (SourceBudget.funds N (Series.body k N p b i (a+1)) l))
    (active : Proof Δ (SourceBudget.funds N t r)) :
    Proof Δ (stored k N table pc f l r p b i S t a) := by
  have children := Placement.cut site
  have size := Series.next (Δ := Δ) k N p b i a
  have hist := (mapOne Lists.indices size).eqTrans (Travel.Birth.rangeNext _)
  exact .conjIntro (record children size grade saved)
    (.conjIntro (liveAt (ChoiceBatch.unpack link) (.refl _) hist grade)
      (.conjIntro children.right active))

end Birth
end Opening
end Physical
end Supply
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
