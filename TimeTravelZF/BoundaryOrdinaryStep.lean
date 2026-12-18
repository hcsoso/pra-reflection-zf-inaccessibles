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

namespace Ordinary
open Frame (fuel inside)
variable {driver : Program 3}

open Selector (route state)
open TreeScan.Library (Reach)
open TreeScan.Library.Encode (code)
open Theory.Compile.TowerReplay (start)
variable {P E fallback : Program 3} {α υ depth nums : Nat}
variable {child : Aux.Tree} {Γ : Aux.Ctx} {bs : List Bool}

def remainingAt (b l : Term n) :=
  Formula.conj (.eq (pointer b) .zero) (Internal.lower (fuel b) (bump 3 (need l)))

def startDraw (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (roof .zero))))
    (ok : Proof Δ (entry (here k driver g i).board h))
    (lt : Proof Δ (Internal.lower h (.unary .succ l)))
    (geo : Proof Δ (inside k (here k driver g i).board x j)) :
    let later := Term.unary .succ i
    let b := (here k driver g later).board
    Proof Δ (.conj (permitted k (compile k driver) g i)
      (.conj (current k (compile k driver) g later)
        (.conj (remainingAt b l) (inside k b x j)))) := by
  let now := here k driver g i
  let b := now.board
  have pos := live ok
  have plan := roofPlan (k := k) (Δ := Δ) (debit b) (i := .zero) (fitOfGap (zeroAdd _))
  have step := draw old cmd (Frame.paid pos) plan
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight step)))
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans
    (Frame.pastControls k (header g).budget now.log b .zero .one
      (.binary (Machine.upperEdges k) (debit b) .zero))
  have cost := (Proof.impElim (zeroCases _) pos).eqTrans (mapOne .succ (leftField ctl).symmEq)
  have left := spend cost (extendBound (.conjRight ok) (margin lt))
  exact .conjIntro (.conjLeft step) (.conjIntro (.conjLeft (.conjRight step))
    (.conjIntro (.conjIntro ((rightField ctl).eqTrans (.conjLeft ok)) left)
      (Frame.afterDrawAt eq geo)))

def finishDraw (ready : Proof Δ (remainingAt (Selector.state k P E fallback g i) l))
    (step : Proof Δ (Selector.advanceAt k P E fallback g i x j)) :
    Proof Δ (entry (Selector.state k P E fallback g (.unary .succ i)) l) := by
  have left := spend (.conjLeft step) (.conjRight ready)
  exact .conjIntro ((Proof.conjLeft (.conjRight step)).eqTrans (.conjLeft ready))
    (withinPrev (withinPrev left))

/-- Stage one issues the progress draw. The next cursor points to the
witness. Its environment and geometry are tracked through the debit. -/
def twoDraws (path : Reach (start k) bs (witnessSite α υ depth nums child Γ))
    (old : Proof Δ (current k (compile k (Selector.route k P E fallback)) g i))
    (cmd : Proof Δ (.eq (inputAt k (Selector.route k P E fallback) g i) (askDraw (roof .zero))))
    (ok : Proof Δ (entry (Selector.state k P E fallback g i) h))
    (lt : Proof Δ (Internal.lower h (.unary .succ l)))
    (atPC : Proof Δ (.eq (Selector.cursor k P E fallback g (.unary .succ i))
      (code (witnessSite α υ depth nums child Γ))))
    (room : Proof Δ (Internal.lower (size (Selector.objects k P E fallback g (.unary .succ i)))
      (.numeral depth)))
    (geo : Proof Δ (inside k (Selector.state k P E fallback g i)
      (Selector.boundAt k P E fallback g (.unary .succ i) α)
      (Selector.boundAt k P E fallback g (.unary .succ i) υ))) :
    let next := Term.unary .succ i
    Proof Δ (.conj (permitted k (compile k (Selector.route k P E fallback)) g i)
      (.conj (Selector.successor k P E fallback g next α υ depth Γ)
        (entry (Selector.state k P E fallback g (.unary .succ next)) l))) := by
  have first := startDraw old cmd ok lt geo
  have res := Proof.conjRight (.conjRight first)
  have paid := Proof.conjLeft res
  have pos := live (h := l) (b := Selector.state k P E fallback g (.unary .succ i))
    (Δ := Δ) (.conjIntro (.conjLeft paid)
      (withinPrev (withinPrev (withinPrev (.conjRight paid)))))
  have second := Selector.run path (.conjLeft (.conjRight first)) atPC room pos (.conjRight res)
  exact .conjIntro (.conjLeft first) (.conjIntro second
    (finishDraw paid (.conjLeft (.conjRight (.conjRight second)))))

end Ordinary
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
