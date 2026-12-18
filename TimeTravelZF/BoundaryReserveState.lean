import TimeTravelZF.BoundaryReserveCredit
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

def time (k : Nat) (N h u i : Term n) (a : Nat) :=
  Term.unary Lists.size (Series.logAt k N h u i a)

/-- The two reserved roofs have common credit. The marker remembers
the current key exactly. The key remembers current representatives
of the archived domain and graph. -/
def state (k : Nat) (N h u i E F p b j z c C D l f L : Term n) :=
  Formula.conj (slot p (time k N h u i 3) (Series.body k N h u i 3))
    (.conj (mem (companions b) (pair j z))
    (.conj (Return.ordinary k b j (dot i .one (time k N h u i 2) c C))
    (.conj (Return.ordinary k b z (dot i .one (time k N h u i 3) c D))
    (.conj (slot D (Series.handle k N h u i 2) j)
    (.conj (slot C E l)
    (.conj (slot C F f)
    (.conj (inBoard k b j)
    (.conj (inBoard k b l)
    (.conj (inBoard k b f)
    (.conj (Return.same b j j) (Internal.lower c L)))))))))))

structure Data (Δ : List (Formula n)) (k : Nat) (N h u i E F p b j z c C D l f L : Term n) where
  past : Proof Δ (slot p (time k N h u i 3) (Series.body k N h u i 3))
  mark : Proof Δ (mem (companions b) (pair j z))
  key : Proof Δ (Return.ordinary k b j (dot i .one (time k N h u i 2) c C))
  marker : Proof Δ (Return.ordinary k b z (dot i .one (time k N h u i 3) c D))
  seen : Proof Δ (slot D (Series.handle k N h u i 2) j)
  domain : Proof Δ (slot C E l)
  graph : Proof Δ (slot C F f)
  hj : Proof Δ (inBoard k b j)
  hl : Proof Δ (inBoard k b l)
  hf : Proof Δ (inBoard k b f)
  selfLink : Proof Δ (Return.same b j j)
  credit : Proof Δ (Internal.lower c L)

def pack (v : Data Δ k N h u i E F p b j z c C D l f L) :
    Proof Δ (state k N h u i E F p b j z c C D l f L) :=
  .conjIntro v.past
    (.conjIntro v.mark
    (.conjIntro v.key
    (.conjIntro v.marker
    (.conjIntro v.seen
    (.conjIntro v.domain
    (.conjIntro v.graph
    (.conjIntro v.hj
    (.conjIntro v.hl
    (.conjIntro v.hf
    (.conjIntro v.selfLink v.credit))))))))))

def unpack (v : Proof Δ (state k N h u i E F p b j z c C D l f L)) :
    Data Δ k N h u i E F p b j z c C D l f L := by
  have s1 := Proof.conjRight v
  have s2 := Proof.conjRight s1
  have s3 := Proof.conjRight s2
  have s4 := Proof.conjRight s3
  have s5 := Proof.conjRight s4
  have s6 := Proof.conjRight s5
  have s7 := Proof.conjRight s6
  have s8 := Proof.conjRight s7
  have s9 := Proof.conjRight s8
  exact ⟨.conjLeft v, .conjLeft s1, .conjLeft s2, .conjLeft s3, .conjLeft s4, .conjLeft s5, .conjLeft s6, .conjLeft s7, .conjLeft s8, .conjLeft s9,
    .conjLeft (.conjRight s9), .conjRight (.conjRight s9)⟩

def initial (N h i : Term n) (he : Proof Δ (inBoard k u E))
    (hf : Proof Δ (inBoard k u F)) :
    Data Δ k N h u i E F (Series.logAt k N h u i 4) (Series.body k N h u i 4)
      (Series.handle k N h u i 2) (Series.handle k N h u i 3) N
      (indices (Series.handle k N h u i 2)) (indices (Series.handle k N h u i 3)) E F N where
  past := Series.archived (l := 3) (h := 4) _ _ _ _ _ (by decide)
  mark := Series.markedAt (l := 2) (h := 4) _ _ _ _ _ (by decide)
  key := Series.ordinaryAt (l := 2) (h := 4) _ _ _ _ _ (by decide)
  marker := Series.ordinaryAt (l := 3) (h := 4) _ _ _ _ _ (by decide)
  seen := Travel.Agreement.rangeSlot (Series.rangeAt (l := 2) (h := 3) _ _ _ _ _ (by decide))
  domain := Travel.Agreement.rangeSlot (earlier N h i he 1)
  graph := Travel.Agreement.rangeSlot (earlier N h i hf 1)
  hj := Series.rangeAt (l := 2) (h := 4) _ _ _ _ _ (by decide)
  hl := earlier N h i he 3
  hf := earlier N h i hf 3
  selfLink := Return.selfAfter _ _ _ _ _ _ (Series.rangeAt (l := 2) (h := 3) k N h u i (by decide))
  credit := withinSelf _

end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
