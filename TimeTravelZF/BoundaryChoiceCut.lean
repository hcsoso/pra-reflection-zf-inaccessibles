import TimeTravelZF.BoundaryChoiceReserve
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

namespace ChoiceBatch
variable {driver : Program 3}

variable {V X Y Z P T : Term n}

open Launch.SourceBudget (funds spent branch)
open Travel.Funding (depth demand required)

def child (ok : Proof Δ (funds N b x)) (sub : Proof Δ (branch N x y))
    (one : Proof Δ (spent b v)) (two : Proof Δ (spent v t)) :
    Proof Δ (funds N t y) := by
  have start := Proof.conjLeft ok
  have room := extendBound (.conjRight start) (Ordinary.margin (.conjLeft sub))
  have next := Ordinary.spend (.conjLeft one) room
  have last := Ordinary.spend (.conjLeft two) next
  have pin := (Proof.conjRight two).eqTrans ((Proof.conjRight one).eqTrans (.conjLeft start))
  exact .conjIntro (.conjIntro pin (withinPrev (withinPrev last))) (.conjRight sub)

def savedAt (k : Nat) (driver : Program 3) (g i a : Term n) :=
  let now := here k driver g i
  Series.body k (header g).budget now.log (debit now.board) a 1

def cost (reg : Proof Δ (registered k driver g i a))
    (paid : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board))) :
    let b := (here k driver g i).board
    Proof Δ (.conj (spent b (savedAt k driver g i a))
      (spent b (here k driver g (.unary .succ i)).board)) := by
  have eq := Proof.conjRight (.conjRight reg)
  have saved := Proof.conjLeft eq
  have done := (Proof.conjRight eq).eqTrans saved
  have pos := Proof.impElim (zeroCases _) paid
  exact .conjIntro (.conjIntro (pos.eqTrans (mapOne .succ (leftField saved).symmEq)) (rightField saved))
    (.conjIntro (pos.eqTrans (mapOne .succ (leftField done).symmEq)) (rightField done))

/-- A progress draw followed by one marked pair. The saved positive
premise and the live negative premise both retain their own allowance. -/
def prepared (k : Nat) (driver : Program 3) (g i f l r : Term n) :=
  let N := (header g).budget
  let next := Term.unary .succ i
  let last := Term.unary .succ next
  Formula.conj (Launch.SourceBudget.progress k driver g i)
    (.conj (registered k driver g next .zero)
    (.conj (Internal.lower N (required f))
    (.conj (funds N (savedAt k driver g next .zero) l)
      (funds N (here k driver g last).board r))))

def prepare (old : Proof Δ (current k (compile k driver) g i))
    (tick : Proof Δ (.eq (inputAt k driver g i) (askDraw (roof .zero))))
    (choose : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)))
    (eq : Proof Δ (.eq x (cutCell f m l r)))
    (ok : Proof Δ (funds (header g).budget (here k driver g i).board x)) :
    Proof Δ (prepared k driver g i f l r) := by
  have bounds := Launch.SourceBudget.cutBounds eq (.conjRight ok)
  have first := Launch.SourceBudget.pay old tick (.conjLeft ok)
  have now := Proof.conjRight first
  have debit := Proof.conjLeft (.conjRight now)
  have left := Proof.conjLeft (.conjRight bounds)
  have right := Proof.conjRight (.conjRight bounds)
  have pos := Ordinary.live (Proof.conjLeft (Launch.SourceBudget.liveChild ok right debit))
  have second := create (.conjLeft now) choose pos (fitOfGap (zeroAdd _))
  have steps := cost second pos
  exact .conjIntro first (.conjIntro second (.conjIntro (.conjLeft bounds)
    (.conjIntro (child ok left debit (.conjLeft steps)) (child ok right debit (.conjRight steps)))))

def extend (old : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (done : Proof Δ (prepared k driver g i f l r)) :
    Proof Δ (Inputs.passes (checkCode k (compile k driver)) (.unary .succ (.unary .succ i)) g) := by
  have first := Proof.conjLeft (.conjLeft done)
  have second := Proof.conjLeft (.conjLeft (.conjLeft (.conjRight done)))
  exact (Inputs.yes (giveGuard second)).eqTrans ((Inputs.yes (giveGuard first)).eqTrans old)

def prepareInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all
      (.imp (current k (compile k driver) (.var 5) (.var 4))
      (.imp (.eq (inputAt k driver (.var 5) (.var 4)) (askDraw (roof .zero)))
      (.imp (.eq (inputAt k driver (.var 5) (.unary .succ (.var 4))) (askPair .zero))
      (.imp (funds (header (.var 5)).budget (here k driver (.var 5) (.var 4)).board
        (cutCell (.var 3) (.var 2) (.var 1) (.var 0)))
        (prepared k driver (.var 5) (.var 4) (.var 3) (.var 1) (.var 0)))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact prepare (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.refl _) (.logical (.premise .zero))

end ChoiceBatch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
