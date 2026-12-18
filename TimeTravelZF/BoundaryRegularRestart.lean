import TimeTravelZF.BoundaryRegularSeal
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

variable {T U V M O W D₀ F₀ G₀ L₀ P₀ R₀ : Term n} {check : Program 3}


def twice (i : Term n) := Term.unary .succ (.unary .succ i)

structure Restart (Δ : List (Formula n)) (k : Nat) (driver : Program 3)
    (g i x y s r a d u v H Z : Term n) where
  trip : Proof Δ (afterTrip k driver g i x y s r a d u v H)
  reset : Proof Δ (Frame.afterReset k driver g (.unary .succ i) (image k u Z))
  next : Proof Δ (candidate k (header g).budget (here k driver g (twice i)).board (image k u Z))
  land : Landing Δ k u (here k driver g i).board (fields a d v r y) (here k driver g (twice i)).board
  archive : Proof Δ (.eq (here k driver g (twice i)).log (here k driver g i).log)

def restart (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askTrip x y s r H)))
    (guard : Return.Guards Δ k (header g).budget (here k driver g i).log
      (here k driver g i).board x y s r a d u v w)
    (enough : Proof Δ (Internal.lower (Return.credit a) (.unary .succ H)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade H))
    (par : Parameter Δ k u (here k driver g i).board a v X Y)
    (pin : Proof Δ (.eq (pointer u) (.unary .succ X)))
    (hz : Proof Δ (inBoard k (here k driver g i).board Z))
    (edge : Proof Δ (mem (down (here k driver g i).board) (pair Z Y)))
    (descend : Proof Δ (.eq (inputAt k driver g (.unary .succ i)) (askReset (image k u Z)))) :
    Restart Δ k driver g i x y s r a d u v H Z := by
  have back := arrive old cmd guard enough le
  have eq := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight back))))
  have ready := pinReady eq par hz edge pin
  have step := takeCandidate (.conjLeft (.conjRight back)) descend ready
  have saved := Proof.conjRight (.conjRight (.conjRight (.conjLeft step)))
  exact ⟨back,.conjLeft step,.conjRight step,(landed eq).reset (.conjRight saved),
    (Proof.conjLeft saved).eqTrans (.conjLeft (.conjRight (.conjRight back)))⟩

def resumed (k : Nat) (driver : Program 3) (g i u Z : Term n) :=
  Formula.conj (permitted k (compile k driver) g i)
    (.conj (permitted k (compile k driver) g (.unary .succ i))
      (.conj (current k (compile k driver) g (twice i))
        (candidate k (header g).budget (here k driver g (twice i)).board (image k u Z))))

def Restart.success (step : Restart Δ k driver g i x y s r a d u v H Z) :
    Proof Δ (resumed k driver g i u Z) :=
  .conjIntro (.conjLeft step.trip) (.conjIntro (.conjLeft step.reset)
    (.conjIntro (.conjLeft (.conjRight step.reset)) step.next))

def Restart.sealedMember (step : Restart Δ k driver g i x y s r a d u v H Z)
    (dom : Parameter Δ k u (here k driver g i).board a v A B)
    (member : Proof Δ (sealAt check k (header g).budget (here k driver g i).log
      (here k driver g i).board Z B T l o c h M O W U V D₀ F₀ G₀ L₀ P₀)) :
    let next := here k driver g (twice i)
    Proof Δ (.conj (resumed k driver g i u Z)
      (sealAt check k (header g).budget next.log next.board (image k u Z) A
        (image k u T) l o (remaining c (fields a d v r y)) (translated k u h)
        (image k u M) (image k u O) W U V D₀ F₀ G₀ L₀ P₀)) :=
  .conjIntro step.success (moveSeal step.land step.archive dom member)

def roofMember (k : Nat) (b Z A : Term n) :=
  Formula.conj (inBoard k b Z) (.conj (inBoard k b A)
    (.conj (mem (down b) (pair Z A)) (.eq (.binary (Machine.roof k) b A) .one)))

def Restart.permanentMember (step : Restart Δ k driver g i x y s r a d u v H Z)
    (dom : Parameter Δ k u (here k driver g i).board a v A B)
    (slot : Proof Δ (slotBound k A))
    (hz : Proof Δ (inBoard k (here k driver g i).board Z))
    (edge : Proof Δ (mem (down (here k driver g i).board) (pair Z B))) :
    Proof Δ (.conj (resumed k driver g i u Z)
      (roofMember k (here k driver g (twice i)).board (image k u Z) A)) :=
  .conjIntro step.success (.conjIntro (.conjLeft step.next) (.conjIntro
    (step.land.left dom.archived) (.conjIntro (step.land.transferEdge dom hz edge) (roofAt _ slot))))

def Restart.ordinaryMember (step : Restart Δ k driver g i x y s r a d u v H Z)
    (dom : Parameter Δ k u (here k driver g i).board a v A B)
    (roof : Proof Δ (Return.ordinary k u A (pair l (pair .one h))))
    (hz : Proof Δ (inBoard k (here k driver g i).board Z))
    (edge : Proof Δ (mem (down (here k driver g i).board) (pair Z B))) :
    Proof Δ (.conj (resumed k driver g i u Z)
      (roofMember k (here k driver g (twice i)).board (image k u Z) A)) :=
  .conjIntro step.success (.conjIntro (.conjLeft step.next) (.conjIntro
    (step.land.left dom.archived) (.conjIntro (step.land.transferEdge dom hz edge)
      (ordinaryRoof (step.land.ordinary (leftOrdinary _ _ roof))))))

end Regularity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
