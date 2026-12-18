import TimeTravelZF.BoundaryCommandExpand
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

variable {driver : Program 3}

def regs (k : Nat) (driver : Program 3) (g i : Term n) := word k (compile k driver) g i
def here (k : Nat) (driver : Program 3) (g i : Term n) := decode (regs k driver g i)
def inputAt (k : Nat) (driver : Program 3) (g i : Term n) :=
  Term.ternary driver i (regs k driver g i) g

def afterDraw (k : Nat) (driver : Program 3) (g i d b m r s a j f x : Term n) :=
  let now := here k driver g i
  let later := here k driver g (.unary .succ i)
  let u := chargedBody d b m r s
  Formula.conj (permitted k (compile k driver) g i)
    (.conj (current k (compile k driver) g (.unary .succ i))
      (.conj (.eq later.tape (addMove k now.tape .draw (cell a .zero)))
        (.conj (.eq later.log (savedPage now.log u))
          (.eq later.board (afterBirth k (header g).budget now.log u .zero (tag j f x))))))

def draw (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw a)))
    (board : Proof Δ (.eq (here k driver g i).board (chargedBody d b m (.unary .succ r) s)))
    (plan : Proof Δ (.eq (.binary (Machine.plan k) (chargedBody d b m r s) a)
      (.unary .succ (tag j f x)))) :
    Proof Δ (afterDraw k driver g i d b m r s a j f x) := by
  let now := here k driver g i
  let later := here k driver g (.unary .succ i)
  let u := chargedBody d b m r s
  have out := (emitDraw k cmd).eqTrans (drawEq board plan)
  have ok : Proof Δ (permitted k (compile k driver) g i) := drawOK out board plan
  have next := nextCurrent old ok
  have eq := (nextEq (Δ := Δ) k (compile k driver) g i).eqTrans (updateEq _ _ _ _)
  have data := rightField (rightField out)
  have arg := rightField (leftField (rightField data))
  have written := Generate.first eq (leftField out) (leftField (rightField out))
  have tapeRead := rightField (rightField (rightField (rightField written)))
  have tape : Proof Δ (.eq later.tape (addMove k now.tape .draw (cell a .zero))) :=
    tapeRead.eqTrans (mapTwo (game k).snoc (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode arg (.refl _))))
  have prev := (Proof.conjLeft old).eqTrans (mapOne .succ (mapTwo .pairCode (.refl _) board))
  have machine := drawOne prev plan
  have same := (Proof.conjLeft next).symmEq.eqTrans
    ((mapTwo (Machine.replay (Machine.init k) (moves k)) tape (.refl _)).eqTrans machine)
  have pairEq := (predSucc _).symmEq.eqTrans ((mapOne .pred same).eqTrans (predSucc _))
  exact .conjIntro ok (.conjIntro next (.conjIntro tape
    (.conjIntro ((pairFields.left _ _).symmEq.eqTrans (leftField pairEq))
      ((pairFields.right _ _).symmEq.eqTrans (rightField pairEq)))))

def reset (cmd : Proof Δ (.eq (inputAt k driver g i) (askReset x)))
    (board : Proof Δ (.eq (here k driver g i).board (Target.body d b m s)))
    (step : Proof Δ (.eq (.ternary (Machine.descendCode k) (header g).budget
      (pair (here k driver g i).log (here k driver g i).board) x)
      (.unary .succ (Target.board (here k driver g i).log d b m (header g).budget (.unary .succ x))))) :
    Proof Δ (permitted k (compile k driver) g i) :=
  resetOK ((emitReset k cmd).eqTrans (resetEq x board)) board step

def trip (cmd : Proof Δ (.eq (inputAt k driver g i) (askTrip x y s r H)))
    (guard : Return.Guards Δ k (header g).budget (here k driver g i).log
      (here k driver g i).board x y s r a d v b w)
    (enough : Proof Δ (Internal.lower (Return.credit a) (.unary .succ H)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade H)) :
    Proof Δ (permitted k (compile k driver) g i) :=
  travelOK ((emitTrip k cmd).eqTrans (travelEq (.refl _) (.refl _) guard)) guard enough le

end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
