import TimeTravelZF.BoundaryRegularDescent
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

/-- Instruction height and formula grade are separate from dot level. -/
def bump : Nat → Term n → Term n
  | 0, t => t
  | j+1, t => .unary .succ (bump j t)
def twice (t : Term n) := Term.binary .add t t
def need (h : Term n) := bump 5 (twice (twice h))
def budget (h G : Term n) := Term.binary .add (bump 10 (twice (twice h))) G
def entry (b h : Term n) :=
  Formula.conj (.eq (pointer b) .zero) (Internal.lower (fuel b) (need h))

def liftBy (j : Nat) (le : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (bump j x) (bump j y)) := by
  induction j with
  | zero => exact le
  | succ _ ih => exact incBound ih

def doubleMono (le : Proof Δ (Internal.lower x y)) :
    Proof Δ (Internal.lower (twice x) (twice y)) :=
  extendBound (Raise.addLeft x le)
    (replaceBound (addComm y x) (.refl _) (Raise.addLeft y le))

def doubleSucc (x : Term n) :
    Proof Δ (.eq (twice (.unary .succ x)) (bump 2 (twice x))) :=
  (succAdd _ _).eqTrans (mapOne .succ (addSucc _ _))

def fourSucc (x : Term n) :
    Proof Δ (.eq (twice (twice (.unary .succ x))) (bump 4 (twice (twice x)))) := by
  have e := doubleSucc (Δ := Δ) x
  exact (mapTwo .add e e).eqTrans ((doubleSucc _).eqTrans
    (mapOne .succ (mapOne .succ (doubleSucc _))))

def margin (lt : Proof Δ (Internal.lower h (.unary .succ l))) :
    Proof Δ (Internal.lower (need h) (bump 4 (need l))) :=
  liftBy 5 (replaceBound (.refl _) (fourSucc l) (doubleMono (doubleMono lt)))

def initial (h G : Term n) :
    Proof Δ (Internal.lower (budget h G) (bump 5 (need h))) :=
  fitOfGap (.refl _)

def grade (h G : Term n) : Proof Δ (Internal.lower (budget h G) G) :=
  fitOfGap (addComm _ _)

def live (ok : Proof Δ (entry b h)) : Proof Δ (nonzeroTerm (fuel b)) :=
  positiveOf (extendBound (.conjRight ok) (liftBy 1 (fitOfGap (zeroAdd (bump 4 (twice (twice h)))))))

def spend (eq : Proof Δ (.eq x (.unary .succ y)))
    (le : Proof Δ (Internal.lower x (.unary .succ z))) : Proof Δ (Internal.lower y z) :=
  Inst.strip (replaceBound eq (.refl _) le)

def childOne (ok : Proof Δ (entry b h)) (lt : Proof Δ (Internal.lower h (.unary .succ l)))
    (cost : Proof Δ (.eq (fuel b) (.unary .succ (fuel t))))
    (same : Proof Δ (.eq (pointer t) (pointer b))) :
    Proof Δ (entry t l) := by
  have paid : Proof Δ (Internal.lower (fuel t) (bump 3 (need l))) :=
    spend cost (extendBound (.conjRight ok) (margin lt))
  exact .conjIntro (same.eqTrans (.conjLeft ok)) (withinPrev (withinPrev (withinPrev paid)))

def childThree (ok : Proof Δ (entry b h)) (lt : Proof Δ (Internal.lower h (.unary .succ l)))
    (cost : Proof Δ (.eq (fuel b) (bump 3 (fuel t))))
    (same : Proof Δ (.eq (pointer t) (pointer b))) :
    Proof Δ (entry t l) := by
  have paid : Proof Δ (Internal.lower (bump 2 (fuel t)) (bump 3 (need l))) :=
    spend cost (extendBound (.conjRight ok) (margin lt))
  exact .conjIntro (same.eqTrans (.conjLeft ok)) (withinPrev (Inst.strip (Inst.strip paid)))

def seedControls (k : Nat) (driver : Program 3) (g : Term n) :
    Proof Δ (.eq (controls (here k driver g .zero).board)
      (pair (.unary .succ (fuel0 g)) (pin0 g))) := by
  have e := (zeroEq (Δ := Δ) k (compile k driver) g).eqTrans (seedEq _ _ _)
  have board := rightField (leftField (leftField e))
  exact (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode board))).eqTrans
    (batchPaid k (header g).budget (header g).archive (dots0 g) (graph0 g) (marks0 g)
      (.unary .succ (fuel0 g)) (pin0 g) (header g).height 4)

def startEntry (k : Nat) (driver : Program 3) (free : Proof Δ (.eq (pin0 g) .zero))
    (cost : Proof Δ (Internal.lower (bump 5 (.unary .succ (fuel0 g))) (budget h a))) :
    Proof Δ (entry (here k driver g .zero).board h) := by
  have ctl := seedControls (Δ := Δ) k driver g
  have bound := extendBound cost (initial h a)
  have left := Inst.strip (Inst.strip (Inst.strip (Inst.strip (Inst.strip bound))))
  exact .conjIntro ((rightField ctl).eqTrans free) (replaceBound (leftField ctl).symmEq (.refl _) left)

end Ordinary
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
