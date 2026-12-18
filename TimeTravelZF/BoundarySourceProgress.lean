import TimeTravelZF.BoundarySourceBranches
import TimeTravelZF.BoundaryOrdinaryRoute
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

namespace SourceBudget
open Theory.Compile
open Travel.Funding (depth demand required)
open Travel.Placement (summary)
open Lowering


/-- An ordinary instruction pays for one progress draw before handing
control to a child. Keep the reserve credit separate from board fuel. -/
def spent (b t : Term n) :=
  Formula.conj (.eq (Frame.fuel b) (.unary .succ (Frame.fuel t)))
    (.eq (pointer t) (pointer b))

def progress (k : Nat) (driver : Program 3) (g i : Term n) :=
  let next := Term.unary .succ i
  let u := here k driver g i
  let v := here k driver g next
  Formula.conj (permitted k (compile k driver) g i)
    (.conj (current k (compile k driver) g next)
      (.conj (spent u.board v.board) (.eq v.amount u.amount)))

def pay (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (roof .zero))))
    (ok : Proof Δ (Ordinary.entry (here k driver g i).board h)) :
    Proof Δ (progress k driver g i) := by
  let now := here k driver g i
  let b := now.board
  have pos := Ordinary.live ok
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have step := draw old cmd (Frame.paid pos) plan
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans
    (Frame.pastControls k (header g).budget now.log b .zero .one
      (.binary (Machine.upperEdges k) (debit b) .zero))
  have cost := (Proof.impElim (zeroCases _) pos).eqTrans (mapOne .succ (leftField ctl).symmEq)
  have out := (emitDraw k cmd).eqTrans (drawEq (Frame.paid pos) plan)
  have written := Generate.first
    ((nextEq (Δ := Δ) k (compile k driver) g i).eqTrans (updateEq _ _ _ _)) (leftField out) (leftField (rightField out))
  have credit := rightField (rightField (rightField (leftField written)))
  exact .conjIntro (.conjLeft step) (.conjIntro (.conjLeft (.conjRight step))
    (.conjIntro (.conjIntro cost (rightField ctl)) credit))

def savedChild (ok : Proof Δ (funds N b x)) (smaller : Proof Δ (branch N x y))
    (eq : Proof Δ (.eq (controls t) (controls b))) : Proof Δ (funds N t y) := by
  have start := Proof.conjLeft ok
  have four := extendBound (.conjRight start) (Ordinary.margin (.conjLeft smaller))
  have enough := withinPrev (withinPrev (withinPrev (withinPrev four)))
  exact .conjIntro (.conjIntro ((mapOne .rightCode eq).eqTrans (.conjLeft start))
    (replaceBound (mapOne .leftCode eq).symmEq (.refl _) enough)) (.conjRight smaller)

def liveChild (ok : Proof Δ (funds N b x)) (smaller : Proof Δ (branch N x y))
    (cost : Proof Δ (spent b t)) : Proof Δ (funds N t y) :=
  .conjIntro (Ordinary.childOne (.conjLeft ok) (.conjLeft smaller) (.conjLeft cost) (.conjRight cost))
    (.conjRight smaller)

def page (k : Nat) (g : Term n) :=
  let cfg := header g
  Series.body k cfg.budget cfg.archive cfg.base cfg.height 3

def savedControls (k : Nat) (driver : Program 3) (g : Term n) :
    Proof Δ (.eq (controls (page k g)) (controls (here k driver g .zero).board)) :=
  (batchPaid k (header g).budget (header g).archive (dots0 g) (graph0 g) (marks0 g)
    (.unary .succ (fuel0 g)) (pin0 g) (header g).height 3).eqTrans
      (Ordinary.seedControls k driver g).symmEq

def seedCredit (k : Nat) (driver : Program 3) (g : Term n) :
    Proof Δ (.eq (here k driver g .zero).amount (header g).budget) := by
  have eq := (zeroEq (Δ := Δ) k (compile k driver) g).eqTrans (seedEq _ _ _)
  exact rightField (rightField (rightField (leftField eq)))

end SourceBudget
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
