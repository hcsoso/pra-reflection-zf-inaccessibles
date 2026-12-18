import TimeTravelZF.BoundaryCommandFrame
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

def guard (out : Proof Δ (.eq z (issuePair src.board a)))
    (paid : Proof Δ (nonzeroTerm (Frame.fuel src.board)))
    (hi : Proof Δ (Internal.lower (.numeral k) a)) :
    Proof Δ (commandGuard k cfg src (raw z) z) := by
  have data := rightField (rightField out)
  have ds := leftField (leftField (leftField data))
  have gs := rightField (leftField (leftField data))
  have ms := leftField (rightField (leftField data))
  have cost := rightField (rightField (leftField data))
  have pin := leftField (leftField (rightField data))
  have level := rightField (leftField (rightField data))
  have body := mapTwo .pairCode ds (mapTwo .pairCode gs (mapTwo .pairCode ms
    (mapTwo .pairCode (mapOne .succ cost) pin)))
  exact miss (.conjIntro (leftField out) (skip (.conjIntro (leftField (rightField out))
    (.conjIntro ((Frame.paid paid).eqTrans body.symmEq)
      (replaceBound (.refl _) level.symmEq hi)))))

def switched (k : Nat) (driver : Program 3) (g i a : Term n) :=
  let now := here k driver g i
  let later := here k driver g (.unary .succ i)
  let b := debit now.board
  let N := (header g).budget
  Formula.conj (permitted k (compile k driver) g i)
    (.conj (current k (compile k driver) g (.unary .succ i))
    (.conj (.eq later.tape (Series.tapeAt k now.tape a 2))
    (.conj (.eq later.log (Series.logAt k N now.log b a 2))
      (.eq later.board (Series.body k N now.log b a 2)))))

def batchEq (eq : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Series.batchAt x 2) (Series.batchAt y 2)) := by
  have e := mapTwo .nodeCode (.refl (.zero : Term n)) eq
  exact mapTwo .nodeCode e (mapTwo .nodeCode e (.refl _))

def run (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askPair a)))
    (paid : Proof Δ (nonzeroTerm (Frame.fuel (here k driver g i).board)))
    (hi : Proof Δ (Internal.lower (.numeral k) a)) :
    Proof Δ (switched k driver g i a) := by
  let now := here k driver g i
  let later := here k driver g (.unary .succ i)
  have out := emitPair k cmd
  have ok : Proof Δ (permitted k (compile k driver) g i) := guard out paid hi
  have next := nextCurrent old ok
  have eq := (nextEq (Δ := Δ) k (compile k driver) g i).eqTrans (updateEq _ _ _ _)
  have data := rightField (rightField out)
  have arg := rightField (leftField (rightField data))
  have written := Generate.paired eq (leftField out) (leftField (rightField out))
  have tapeRead := rightField (rightField (rightField (rightField written)))
  have tape : Proof Δ (.eq later.tape (Series.tapeAt k now.tape a 2)) :=
    tapeRead.eqTrans (mapTwo (game k).snoc (.refl _) (mapTwo .nodeCode (.refl _) (batchEq arg)))
  have prev := (Proof.conjLeft old).eqTrans
    (mapOne .succ (mapTwo .pairCode (.refl _) (Frame.paid paid)))
  have machine := Series.runEq prev hi 1
  have same := (Proof.conjLeft next).symmEq.eqTrans
    ((mapTwo (Machine.replay (Machine.init k) (moves k)) tape (.refl _)).eqTrans machine)
  have pairEq := (predSucc _).symmEq.eqTrans ((mapOne .pred same).eqTrans (predSucc _))
  exact .conjIntro ok (.conjIntro next (.conjIntro tape
    (.conjIntro ((pairFields.left _ _).symmEq.eqTrans (leftField pairEq))
      ((pairFields.right _ _).symmEq.eqTrans (rightField pairEq)))))

end ChoiceBatch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
