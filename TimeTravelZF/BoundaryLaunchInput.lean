import TimeTravelZF.BoundaryIdentityRecover
import TimeTravelZF.BoundaryOrdinaryBudget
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

/-- The input stores fuel after two more debits. The header restores
one unit, while the incoming replay equation restores both. -/
def packInput (N p b c r i x y t a : Term n) :=
  let data := chargedBody (fst b) (parts b) (companions b) c r
  pair (pair (pair N (pair p data)) (pair i (pair x y))) (pair t a)

structure Fields (Δ : List (Formula n)) (g N p b c r i x y t a : Term n) where
  budget : Proof Δ (.eq (header g).budget N)
  log : Proof Δ (.eq (header g).archive p)
  dots : Proof Δ (.eq (dots0 g) (fst b))
  graph : Proof Δ (.eq (graph0 g) (parts b))
  marks : Proof Δ (.eq (marks0 g) (companions b))
  fuel : Proof Δ (.eq (fuel0 g) c)
  pin : Proof Δ (.eq (pin0 g) r)
  height : Proof Δ (.eq (header g).height i)
  domain : Proof Δ (.eq (header g).domain x)
  target : Proof Δ (.eq (header g).graph y)
  tape : Proof Δ (.eq (prior g) t)
  data : Proof Δ (.eq (snd (snd g)) a)

def fields (N p b c r i x y t a : Term n) :
    Fields Δ (packInput N p b c r i x y t a) N p b c r i x y t a := by
  have eq := Proof.refl (Δ := Δ) (packInput N p b c r i x y t a)
  have head := leftField (leftField eq)
  have body := rightField (rightField head)
  have tail := rightField (rightField body)
  have args := rightField (leftField eq)
  exact ⟨leftField head, leftField (rightField head), leftField body,
    leftField (rightField body), leftField tail, leftField (rightField tail),
    rightField (rightField tail), leftField args, leftField (rightField args),
    rightField (rightField args), leftField (rightField eq), rightField (rightField eq)⟩

namespace Fields
variable (F : Fields Δ g N p b c r i x y t a)
include F

def baseEq : Proof Δ (.eq (header g).base
    (chargedBody (fst b) (parts b) (companions b) (.unary .succ c) r)) :=
  mapTwo .pairCode F.dots (mapTwo .pairCode F.graph (mapTwo .pairCode F.marks
    (mapTwo .pairCode (mapOne .succ F.fuel) F.pin)))

def sizeEq : Proof Δ (.eq (width k (header g).base) (width k b)) :=
  (Permanent.widthEq _ _).eqTrans ((mapTwo .add (.refl _)
    (mapOne Lists.size ((pairFields.left _ _).eqTrans F.dots))).eqTrans
    (Permanent.widthEq _ _).symmEq)

def preserve (old : Proof Δ (Identity.state k p b)) :
    Proof Δ (Identity.state k (header g).archive (header g).base) :=
  Identity.rewriteState F.log F.baseEq
    (Identity.replaceControls _ (Identity.rewriteState (.refl _) (Frame.unpack b).symmEq old))

def enter (prev : Proof Δ (.eq (resultAt k N t) (.unary .succ (pair p b))))
    (ctrl : Proof Δ (.eq (controls b) (pair (.unary .succ (.unary .succ c)) r)))
    (hi : Proof Δ (Internal.lower (.numeral k) i))
    (hx : Proof Δ (inBoard k b x)) (hy : Proof Δ (inBoard k b y)) :
    Proof Δ (incoming k (fst g) (prior g)) := by
  have ctl := (mapTwo .pairCode (mapOne .succ (mapOne .succ F.fuel)) F.pin).eqTrans ctrl.symmEq
  have board := (mapTwo .pairCode F.dots (mapTwo .pairCode F.graph
    (mapTwo .pairCode F.marks ctl))).eqTrans (Frame.unpack b).symmEq
  have step := (mapTwo (Machine.replay (Machine.init k) (moves k)) F.tape F.budget).eqTrans prev
  exact .conjIntro (step.eqTrans (mapOne .succ (mapTwo .pairCode F.log board)).symmEq)
    (.conjIntro (replaceBound (.refl _) F.height.symmEq hi)
      (.conjIntro (replaceBound F.sizeEq.symmEq (mapOne .succ F.domain.symmEq) hx)
        (replaceBound F.sizeEq.symmEq (mapOne .succ F.target.symmEq) hy)))

end Fields

end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
