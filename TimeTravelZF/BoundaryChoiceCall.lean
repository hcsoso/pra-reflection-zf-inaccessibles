import TimeTravelZF.BoundaryChoiceRegister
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


def pasteData (N z j l A B c C D : Term n) :=
  fields (dot l .one A c C) (dot l .one B c D) (dot l .one A N (indices j)) j z

def active (k : Nat) (driver : Program 3) (g i x z u j l A B c C D : Term n) :=
  let now := here k driver g i
  linked k (header g).budget now.log now.board x z u j l A B c C D

def returnedAt (k : Nat) (driver : Program 3) (g i x z u j l A B c C D H : Term n) :=
  let N := (header g).budget
  let later := here k driver g (.unary .succ i)
  Formula.conj (Regularity.afterTrip k driver g i x z z j (dot l .one A c C) (dot l .one B c D)
      u (dot l .one A N (indices j)) H)
    (.conj (.eq (controls later.board) (controls u))
      (Internal.lower (cap (pasteData N z j l A B c C D)) H))

def call (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askTrip x z z j H)))
    (link : Proof Δ (active k driver g i x z u j l A B c C D))
    (credit : Proof Δ (Internal.lower c (.unary .succ H)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade H)) :
    Proof Δ (returnedAt k driver g i x z u j l A B c C D H) := by
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd H))))
  have guard := (ChoiceBatch.unpack link).guards pos
  have enough := replaceBound (Reserve.amount l A c C).symmEq (.refl _) credit
  have result := Regularity.arrive old cmd guard enough le
  have out := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight result))))
  have ctl := controlEq (out.eqTrans (outputEq _ _ _ _))
  let N := (header g).budget
  have cut : Proof Δ (.eq (cap (pasteData N z j l A B c C D))
      (.unary .pred (Return.credit (dot l .one A c C)))) :=
    mapOne .pred (paidFields _ _ _ _ (.refl _))
  exact .conjIntro result (.conjIntro ctl
    (replaceBound cut.symmEq (.refl _) (prevAllowance enough)))

/-- The saved pivot has the identity history. Each old parameter is
identified with its current representative on the copied side. -/
def parameter (result : Proof Δ (returnedAt k driver g i x z u j l A B c C D H))
    (earlier : Proof Δ (Internal.lower j (.unary .succ X)))
    (left : Proof Δ (inBoard k u X))
    (right : Proof Δ (inBoard k (here k driver g i).board Y))
    (read : Proof Δ (slot C X Y)) :
    Proof Δ (Return.same (here k driver g (.unary .succ i)).board X (image k u Y)) := by
  have out := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjLeft result)))))
  have lhs := Reserve.entry l A (header g).budget (Travel.Agreement.rangeSlot earlier)
  have rhs := Reserve.entry l A c read
  exact changeMem (mapOne .leftCode (mapOne .leftCode (mapOne .rightCode out)))
    (viaParameter (dot l .one B c D) j z left right lhs rhs)

def invocation (k : Nat) (driver : Program 3) (g i x z u j l A B c C D H : Term n) :=
  Formula.imp (current k (compile k driver) g i)
    (.imp (.eq (inputAt k driver g i) (askTrip x z z j H))
    (.imp (active k driver g i x z u j l A B c C D)
    (.imp (Internal.lower c (.unary .succ H))
    (.imp (Internal.lower (here k driver g i).grade H)
      (returnedAt k driver g i x z u j l A B c C D H)))))

def callInPRA (k : Nat) (driver : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (invocation k driver (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  repeat apply Proof.impIntro
  exact call (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) assumeEq

end ChoiceBatch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
