import TimeTravelZF.BoundaryRowLabels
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

/-- One link of the chain. The birth tick simultaneously selects the
annotation and the board just before the insert. -/
def link (k : Nat) (P B L u v a t r q : Term n) :=
  Formula.conj (inBoard k B u)
    (.conj (inBoard k B v)
    (.conj (mem (down B) (pair u v))
    (.conj (Return.ordinary k B v a)
    (.conj (Travel.slot L t r) (Travel.slot P t q)))))

def transport (pages : Proof Δ (.eq Q P)) (board : Proof Δ (.eq C B))
    (labels : Proof Δ (.eq Y L)) (pt : Proof Δ (.eq y v))
    (h : Proof Δ (link k P B L u v a t r q)) :
    Proof Δ (link k Q C Y u y a t r q) := by
  have w := mapOne (Machine.width k) board.symmEq
  have gr := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode board))
  have right := Proof.conjRight h
  have edges := Proof.conjRight right
  have recs := Proof.conjRight edges
  have slots := Proof.conjRight recs
  exact .conjIntro (replaceBound w (.refl _) (.conjLeft h))
    (.conjIntro (replaceBound w (mapOne .succ pt.symmEq) (.conjLeft right))
    (.conjIntro ((mapTwo Lists.member gr (mapTwo .pairCode (.refl _) pt)).eqTrans (.conjLeft edges))
    (.conjIntro ((mapTwo (Machine.ordinary k) board pt).eqTrans (.conjLeft recs))
    (.conjIntro ((mapTwo Lists.lookup labels (.refl _)).eqTrans (.conjLeft slots))
      ((mapTwo Lists.lookup pages (.refl _)).eqTrans (.conjRight slots))))))

def keep (M x c i : Term n) (h : Proof Δ (link k P B L u v a t r q)) :
    Proof Δ (link k (savedPage P B) (put k M P B c x) (savedPage L (label i))
      u v a t r q) := by
  have hu := Proof.conjLeft h
  have hv := Proof.conjLeft (Proof.conjRight h)
  have edges := Proof.conjRight (Proof.conjRight h)
  have recs := Proof.conjRight edges
  have slots := Proof.conjRight recs
  exact .conjIntro (Reserve.after _ _ _ _ _ _ hu)
    (.conjIntro (Reserve.after _ _ _ _ _ _ hv)
    (.conjIntro (Permanent.preserve _ _ _ _ _ _ hu hv (.conjLeft edges))
    (.conjIntro (Return.old _ _ _ _ _ _ (.conjLeft recs))
    (.conjIntro (Travel.Birth.old _ (.conjLeft slots)) (Travel.Birth.old _ (.conjRight slots))))))

def stamp (k : Nat) (M p b x : Term n) :=
  Permanent.record M p (width k b) (level k b x) .zero

def create (M c i : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (link k (savedPage p b) (put k M p b c x) (savedPage L (label i))
      x (width k b) (stamp k M p b x) (size p) (label i) b) :=
  .conjIntro (Reserve.after _ _ _ _ _ _ hx)
    (.conjIntro (fresh _ _ _ _ _ _)
    (.conjIntro (insertEdge _ _ _ hx)
    (.conjIntro (born _ _ _ _ _ _ _ _)
    (.conjIntro (labelAt i al) (Series.pageLast _ _)))))

def atStage (k : Nat) (M p b x L i u v a t r q : Term n) :=
  link k (pagesAt k M p b x i) (boardAt k M p b x i) (tags L i) u v a t r q

def initialLink (M : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    Proof Δ (atStage k M p b x L .zero x (point k b .zero)
      (stamp k M p b x) (size p) (label .zero) b) := by
  have eq := readBack (firstOutput M p hx)
  exact transport (leftField eq) (rightField eq) (first L) (addZero _) (create _ _ _ hx al)

def successorLink (M i : Term n) (hx : Proof Δ (inBoard k b x)) (al : Proof Δ (aligned L p)) :
    let P := pagesAt k M p b x i
    let B := boardAt k M p b x i
    let u := point k b i
    Proof Δ (atStage k M p b x L (.unary .succ i) u (point k b (.unary .succ i))
      (stamp k M P B u) (size P) (label (.unary .succ i)) B) := by
  have ok := success M p i hx
  have eq := readBack (nextOutput ok)
  exact transport (leftField eq) (rightField eq) (append L _)
    ((addSucc _ _).eqTrans (Proof.conjRight ok).symmEq)
    (create M .one _ (active ok) (matchesAt M i hx al))

def keepNext (hx : Proof Δ (inBoard k b x))
    (prev : Proof Δ (atStage k M p b x L i u v a t r q)) :
    Proof Δ (atStage k M p b x L (.unary .succ i) u v a t r q) := by
  have eq := readBack (nextOutput (success M p i hx))
  exact transport (leftField eq) (rightField eq) (append L _) (.refl _)
    (keep M (point k b i) .one _ prev)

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
