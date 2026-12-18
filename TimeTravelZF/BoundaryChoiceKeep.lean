import TimeTravelZF.BoundaryChoiceCall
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


namespace Link

def controlsOnly (old : Link Δ k N p (Target.body d g m s) x z u j i A B c C D) (r : Term n) :
    Link Δ k N p (Target.body d g m r) x z u j i A B c C D := by
  have ds : Proof Δ (.eq (fst (Target.body d g m r)) (fst (Target.body d g m s))) :=
    (pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq
  have len := (Permanent.widthEq (Δ := Δ) k (Target.body d g m r)).eqTrans
    ((mapTwo .add (.refl _) (mapOne Lists.size ds)).eqTrans (Permanent.widthEq _ _).symmEq)
  have ms (t : Term n) : Proof Δ (.eq (companions (Target.body d g m t)) m) :=
    leftField (rightField (pairFields.right _ _))
  have gs (t : Term n) : Proof Δ (.eq (parts (Target.body d g m t)) g) :=
    leftField (pairFields.right _ _)
  have move {y v : Term n} (hit : Proof Δ (Return.ordinary k (Target.body d g m s) y v)) :
      Proof Δ (Return.ordinary k (Target.body d g m r) y v) := by
    have le := ordinaryBound hit
    exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup ds (.refl _)).eqTrans
      ((Return.readEq _ le).symmEq.eqTrans hit))
  exact ⟨changeMem ((ms r).eqTrans (ms s).symmEq) old.marked, move old.key, move old.marker,
    old.past, old.pivot, old.seen, replaceBound len.symmEq (.refl _) old.bound,
    changeMem (mapOne .leftCode ((gs r).eqTrans (gs s).symmEq)) old.selfLink⟩

def pay (old : Link Δ k N p b x z u j i A B c C D) :
    Link Δ k N p (debit b) x z u j i A B c C D :=
  (old.change (.refl _) (Frame.unpack b).symmEq).controlsOnly _

def series (old : Link Δ k N p b x z u j i A B c C D) (a : Term n) (len : Nat) :
    Link Δ k N (Series.logAt k N p b a len) (Series.body k N p b a len) x z u j i A B c C D := by
  induction len with
  | zero => exact old
  | succ h ih => exact ih.add (Series.flag h) a .one (.binary (Machine.upperEdges k)
      (Series.body k N p b a h) a)

end Link

def keepPair (old : Proof Δ (active k driver g i x z u j l A B c C D))
    (step : Proof Δ (switched k driver g i a)) :
    Proof Δ (active k driver g (.unary .succ i) x z u j l A B c C D) := by
  have next := Proof.conjRight (.conjRight (.conjRight step))
  exact (((ChoiceBatch.unpack old).pay.series a 2).change (.conjLeft next) (.conjRight next)).give

def keepDraw (old : Proof Δ (active k driver g i x z u j l A B c C D))
    (before : Proof Δ (.eq (here k driver g i).board (chargedBody d b m (.unary .succ r) s)))
    (step : Proof Δ (afterDraw k driver g i d b m r s a h f w)) :
    Proof Δ (active k driver g (.unary .succ i) x z u j l A B c C D) := by
  have next := Proof.conjRight (.conjRight (.conjRight step))
  have log := Proof.conjLeft next
  have board := Proof.conjRight next
  have paid := (ChoiceBatch.unpack old).change (.refl _) before.symmEq
  exact (((paid.controlsOnly (pair r s)).add .zero h f w).change log board).give

def keepRight (old : Proof Δ (active k driver g i x z u j l A B c C D))
    (step : Proof Δ (Regularity.afterTrip k driver g i X Y Z J a d v t H)) :
    let q := fields a d t J Y
    Proof Δ (active k driver g (.unary .succ i) (image k v x) (image k v z) u j l A B
      (remaining c q) (translated k v C) (translated k v D)) := by
  have data := Proof.conjRight (.conjRight step)
  have output := Proof.conjRight (.conjRight (.conjRight data))
  exact (((ChoiceBatch.unpack old).copyRight v (fields a d t J Y)).change
    (.conjLeft data) output).give

def keepLeft (old : Proof Δ (linked k (header g).budget (here k driver g i).log
      v x z u j l A B c C D))
    (step : Proof Δ (Regularity.afterTrip k driver g i X Y Z J a d v t H)) :
    Proof Δ (active k driver g (.unary .succ i) x z u j l A B c C D) := by
  have data := Proof.conjRight (.conjRight step)
  have output := Proof.conjRight (.conjRight (.conjRight data))
  exact (((ChoiceBatch.unpack old).stayLeft _ (fields a d t J Y)).change
    (.conjLeft data) output).give

end ChoiceBatch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
