import TimeTravelZF.BoundaryRegionDispatch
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

namespace Region
open Travel.Agreement.ProofTree.Depth


def rewriteBoard (eq : Proof Δ (.eq u b)) (old : Proof Δ (board k b)) : Proof Δ (board k u) := by
  have edges := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))
  exact (mapTwo (Inputs.check (Inputs.Archive.Entries.step (test k))) (mapOne Lists.size edges)
    (mapTwo .pairCode edges eq)).eqTrans old

def changePlan (N p b c : Term n) (eq : Proof Δ (.eq t u)) :
    Proof Δ (.eq (afterBirth k N p b c t) (afterBirth k N p b c u)) := by
  have arg := mapTwo .pairCode (.refl c) eq
  exact mapThree (Machine.closeBoard k)
    (mapThree (Machine.enlargeCode k) (.refl _) (.refl _) arg)
    (mapOne .leftCode (mapThree Machine.graph (.refl _) (.refl _) arg))
    (mapThree Machine.extras (.refl _) (.refl _) arg)

def execute (N p c : Term n) (ok : Proof Δ (Identity.coherent k b)) (old : Proof Δ (board k b))
    (h : Proof Δ (.eq (.binary (Machine.plan k) b a) (.unary .succ t))) :
    Proof Δ (board k (afterBirth k N p b c t)) := by
  let x := snd (.unary .pred a)
  refine casesOf (branches h) ?_ ?_
  · have eq := readRoof (k := k) (b := b) (i := x) (t := t)
      (Δ := Formula.eq (.binary (Machine.roofPlan k) b x) (.unary .succ t) :: Δ) assumeEq
    exact rewriteBoard (changePlan N p b c eq) (roof N p c x (PRA.under _ ok) (PRA.under _ old))
  · have info := readInsert (k := k) (b := b) (i := x) (t := t)
      (Δ := Formula.eq (.binary (Machine.basePlan k) b x) (.unary .succ t) :: Δ) assumeEq
    exact rewriteBoard (changePlan N p b c (.conjRight info))
      (insert N p c (PRA.under _ ok) (PRA.under _ old) (.conjLeft info))

def planLaw (k : Nat) (N p b c a t : Term n) :=
  Formula.imp (Identity.coherent k b) (.imp (board k b)
    (.imp (.eq (.binary (Machine.plan k) b a) (.unary .succ t))
      (board k (afterBirth k N p b c t))))

def planInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (planLaw k
      (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))) := by
  repeat apply Proof.allIntro
  unfold planLaw
  repeat apply Proof.impIntro
  exact execute _ _ _ (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

end Region
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
