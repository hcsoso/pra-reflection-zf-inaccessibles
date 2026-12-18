import TimeTravelZF.BoundaryReserveTravel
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

/-- The fixed data are the budget, the archive and debited board before
the batch, its level and the two original parameter positions. -/
structure Header (n : Nat) where
  budget : Term n
  archive : Term n
  base : Term n
  height : Term n
  domain : Term n
  graph : Term n

structure Row (n : Nat) where
  log : Term n
  board : Term n
  key : Term n
  marker : Term n
  amount : Term n
  first : Term n
  second : Term n
  domain : Term n
  graph : Term n
  grade : Term n
  tape : Term n

def origin (g : Term n) := snd (snd (fst (fst g)))
def dots0 (g : Term n) := fst (origin g)
def graph0 (g : Term n) := fst (snd (origin g))
def marks0 (g : Term n) := fst (snd (snd (origin g)))
def fuel0 (g : Term n) := fst (snd (snd (snd (origin g))))
def pin0 (g : Term n) := snd (snd (snd (snd (origin g))))

def header (g : Term n) : Header n :=
  ⟨(fst (fst (fst g))), (fst (snd (fst (fst g)))),
    chargedBody (dots0 g) (graph0 g) (marks0 g) (.unary .succ (fuel0 g)) (pin0 g),
    (fst (snd (fst g))), (fst (snd (snd (fst g)))), (snd (snd (snd (fst g))))⟩

def pageAt (g i : Term n) := Env.get (snd g) i
def row (g i : Term n) : Row n :=
  let t := fst (pageAt g i)
  ⟨(fst (fst (fst t))),
    (snd (fst (fst t))),
    (fst (snd (fst t))),
    (fst (snd (snd (fst t)))),
    (snd (snd (snd (fst t)))),
    (fst (fst (snd t))),
    (fst (snd (fst (snd t)))),
    (snd (snd (fst (snd t)))),
    (fst (snd (snd t))),
    (fst (snd (snd (snd t)))),
    (snd (snd (snd (snd t))))⟩

def command (g i : Term n) := snd (pageAt g i)

def matchesRow (r s : Row n) :=
  Formula.conj (.eq r.log s.log)
    (.conj (.eq r.board s.board)
    (.conj (.eq r.key s.key)
    (.conj (.eq r.marker s.marker)
    (.conj (.eq r.amount s.amount)
    (.conj (.eq r.first s.first)
    (.conj (.eq r.second s.second)
    (.conj (.eq r.domain s.domain)
    (.conj (.eq r.graph s.graph)
    (.conj (.eq r.grade s.grade) (.eq r.tape s.tape))))))))))

def ready (k : Nat) (h : Header n) (r : Row n) :=
  Formula.conj (.eq (resultAt k h.budget r.tape) (.unary .succ (pair r.log r.board)))
    (state k h.budget h.archive h.base h.height h.domain h.graph r.log r.board r.key
      r.marker r.amount r.first r.second r.domain r.graph r.grade)

variable {cfg : Header n} {src dst : Row n}
def transfer (eq : Proof Δ (matchesRow dst src)) (old : Proof Δ (ready k cfg src)) :
    Proof Δ (ready k cfg dst) := by
  have h1 := Proof.conjRight eq
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have e0 := Proof.conjLeft eq
  have e1 := Proof.conjLeft h1
  have e2 := Proof.conjLeft h2
  have e3 := Proof.conjLeft h3
  have e4 := Proof.conjLeft h4
  have e5 := Proof.conjLeft h5
  have e6 := Proof.conjLeft h6
  have e7 := Proof.conjLeft h7
  have e8 := Proof.conjLeft h8
  have e9 := Proof.conjLeft h9
  have e10 := Proof.conjRight h9
  have data := unpack (.conjRight old)
  have widthMove := mapOne (Machine.width k) e1
  have marks := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e1))
  have graph := mapOne .leftCode (mapOne .leftCode (mapOne .rightCode e1))
  have key := mapTwo .pairCode (Proof.refl (Δ := Δ) cfg.height)
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (time k cfg.budget cfg.archive cfg.base cfg.height 2))
      (mapTwo .pairCode e4 e5)))
  have marker := mapTwo .pairCode (Proof.refl (Δ := Δ) cfg.height)
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (time k cfg.budget cfg.archive cfg.base cfg.height 3))
      (mapTwo .pairCode e4 e6)))
  refine .conjIntro ((mapTwo (Machine.replay (Machine.init k) (moves k)) e10 (.refl _)).eqTrans
    ((Proof.conjLeft old).eqTrans (mapOne .succ (mapTwo .pairCode e0 e1)).symmEq)) (pack ?_)
  exact {
    past := (mapTwo Lists.lookup e0 (.refl _)).eqTrans data.past
    mark := (mapTwo Lists.member marks (mapTwo .pairCode e2 e3)).eqTrans data.mark
    key := (mapTwo (Machine.ordinary k) e1 e2).eqTrans (data.key.eqTrans (mapOne .succ key).symmEq)
    marker := (mapTwo (Machine.ordinary k) e1 e3).eqTrans (data.marker.eqTrans (mapOne .succ marker).symmEq)
    seen := (mapTwo Lists.lookup e6 (.refl _)).eqTrans (data.seen.eqTrans (mapOne .succ e2).symmEq)
    domain := (mapTwo Lists.lookup e5 (.refl _)).eqTrans (data.domain.eqTrans (mapOne .succ e7).symmEq)
    graph := (mapTwo Lists.lookup e5 (.refl _)).eqTrans (data.graph.eqTrans (mapOne .succ e8).symmEq)
    hj := replaceBound widthMove.symmEq (mapOne .succ e2).symmEq data.hj
    hl := replaceBound widthMove.symmEq (mapOne .succ e7).symmEq data.hl
    hf := replaceBound widthMove.symmEq (mapOne .succ e8).symmEq data.hf
    selfLink := (mapTwo Lists.member graph (mapTwo .pairCode e2 e2)).eqTrans data.selfLink
    credit := replaceBound e4.symmEq e9.symmEq data.credit }

end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
