import TimeTravelZF.BoundaryRegularReturn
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

namespace Regularity
variable {driver : Program 3} {X Y Z I : Term n}

def candidate (k : Nat) (N b x : Term n) :=
  Formula.conj (inBoard k b x)
    (.conj (.eq (pointer b) (.unary .succ x)) (.eq (Frame.fuel b) N))

def resetCandidate (eq : Proof Δ (.eq t (Frame.refilled N b x)))
    (hx : Proof Δ (inBoard k b x)) :
    Proof Δ (candidate k N t x) := by
  have ctl := controlEq eq
  have len := (widthEq k _).eqTrans ((mapTwo .add (.refl _)
    (mapOne Lists.size (leftField eq))).eqTrans (widthEq _ _).symmEq)
  exact .conjIntro (replaceBound len.symmEq (.refl _) hx)
    (.conjIntro (rightField ctl) (leftField ctl))

def takeCandidate (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askReset x)))
    (ready : Proof Δ (Frame.mayPin k (here k driver g i).board x)) :
    Proof Δ (.conj (Frame.afterReset k driver g i x)
      (candidate k (header g).budget (here k driver g (.unary .succ i)).board x)) := by
  have step := Frame.perform old cmd ready
  exact .conjIntro step (resetCandidate (.conjRight (.conjRight (.conjRight (.conjRight step))))
    (.conjLeft ready))

def beginSearch (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askReset x)))
    (hx : Proof Δ (inBoard k (here k driver g i).board x))
    (free : Proof Δ (.eq (pointer (here k driver g i).board) .zero)) :
    Proof Δ (.conj (Frame.afterReset k driver g i x)
      (candidate k (header g).budget (here k driver g (.unary .succ i)).board x)) :=
  takeCandidate old cmd (.conjIntro hx
    (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ free)))))

def resume (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askTrip x y s r H)))
    (guard : Return.Guards Δ k (header g).budget (here k driver g i).log
      (here k driver g i).board x y s r a d u v w)
    (enough : Proof Δ (Internal.lower (Return.credit a) (.unary .succ H)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade H))
    (ch : Challenge Δ k u (here k driver g i).board a v I X Y Z)
    (descend : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askReset (image k u Z)))) :
    let next := Term.unary .succ i
    Proof Δ (.conj (afterTrip k driver g i x y s r a d u v H)
      (.conj (Frame.afterReset k driver g next (image k u Z))
        (candidate k (header g).budget (here k driver g (.unary .succ next)).board (image k u Z)))) := by
  have back := arrive old cmd guard enough le
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight back))))
  have step := takeCandidate (.conjLeft (.conjRight back)) descend (eligible eq ch)
  exact .conjIntro back step

end Regularity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
