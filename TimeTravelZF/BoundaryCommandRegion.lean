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

namespace Frame

/-- A local roof may be drawn for any input in this region. Storing
only a graph edge would lose the level bound needed by the plan. -/
def inside (k : Nat) (b x j : Term n) :=
  Formula.conj (slotBound k j) (.conj (inBoard k b x) (Internal.lower j (level k b x)))

def smallerSlot (b : Term n) (hj : Proof Δ (slotBound k j))
    (lt : Proof Δ (Internal.lower j (.unary .succ x))) :
    Proof Δ (inside k b x j) := by
  have small : Proof Δ (slotBound k x) := extendBound (withinPrev hj) lt
  exact .conjIntro hj (.conjIntro (within b small)
    (replaceBound (.refl _) (levelAt b small).symmEq lt))

def enlarge (ok : Proof Δ (inside k b x j)) (hi : Proof Δ (slotBound k i))
    (le : Proof Δ (Internal.lower i j)) :
    Proof Δ (inside k b x i) :=
  .conjIntro hi (.conjIntro (.conjLeft (.conjRight ok))
    (extendBound le (.conjRight (.conjRight ok))))

def available (ok : Proof Δ (inside k b x j)) :
    Proof Δ (mem (.binary (Machine.region k) b j) x) :=
  regionMember (.conjLeft (.conjRight ok)) (.conjRight (.conjRight ok))

def atClosure (g a : Term n) (ok : Proof Δ (inside k b x j)) :
    Proof Δ (below k b g a x j) :=
  belowRoof g a (.conjLeft (.conjRight ok)) (.conjLeft ok) (.conjRight (.conjRight ok))

def atDebit (ok : Proof Δ (inside k b x j)) :
    Proof Δ (inside k (debit b) x j) := by
  have hx := Proof.conjLeft (.conjRight ok)
  exact .conjIntro (.conjLeft ok) (.conjIntro (replaceBound (debitWidth _ _).symmEq (.refl _) hx)
    (replaceBound (.refl _) (debitLevel hx).symmEq (.conjRight (.conjRight ok))))

def afterDrawAt (eq : Proof Δ (.eq t (past k N p b i f e)))
    (ok : Proof Δ (inside k b x j)) :
    Proof Δ (inside k t x j) := by
  have hx := Proof.conjLeft (.conjRight ok)
  have w := (mapOne (Machine.width k) eq).eqTrans (pastWidth _ _ _ _ _ _ _)
  have lvl := (mapTwo (Machine.level k) eq (.refl _)).eqTrans (pastLevel N p i f e hx)
  exact .conjIntro (.conjLeft ok) (.conjIntro (replaceBound w.symmEq (.refl _) (withinNext hx))
    (replaceBound (.refl _) lvl.symmEq (.conjRight (.conjRight ok))))

def freshAt (eq : Proof Δ (.eq t (past k N p b i f e)))
    (hj : Proof Δ (slotBound k j)) (le : Proof Δ (Internal.lower j i)) :
    Proof Δ (inside k t (width k b) j) := by
  have w := (mapOne (Machine.width k) eq).eqTrans (pastWidth _ _ _ _ _ _ _)
  have lvl := (mapTwo (Machine.level k) eq (.refl _)).eqTrans (freshLevel k N p b i f e)
  exact .conjIntro hj (.conjIntro (replaceBound w.symmEq (.refl _) (withinSelf _))
    (replaceBound (.refl _) lvl.symmEq le))

def retained (b q c r : Term n) (ok : Proof Δ (inside k u x j)) :
    Proof Δ (inside k (restored k u b q c r) x j) := by
  have hx := Proof.conjLeft (.conjRight ok)
  exact .conjIntro (.conjLeft ok) (.conjIntro (keepBound b q c r hx)
    (replaceBound (.refl _) (levelOfPrefix hx (keepDot b q c r)).symmEq
      (.conjRight (.conjRight ok))))

def copied (u q c r : Term n) (ok : Proof Δ (inside k b x j)) :
    Proof Δ (inside k (restored k u b q c r) (image k u x) j) := by
  have hx := Proof.conjLeft (.conjRight ok)
  exact .conjIntro (.conjLeft ok) (.conjIntro (copyBound u q c r hx)
    (replaceBound (.refl _) (copiedLevel u q c r hx).symmEq (.conjRight (.conjRight ok))))

def relocate (u q c r : Term n) (ok : Proof Δ (inside k b x j)) :
    Proof Δ (inside k (restored k u b q c r) (image k u x) (image k u j)) := by
  have eq := pinned (count u) (.conjLeft ok)
  have moved := copied u q c r ok
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ eq.symmEq) (.conjLeft ok))
    (.conjIntro (.conjLeft (.conjRight moved))
      (replaceBound eq.symmEq (.refl _) (.conjRight (.conjRight moved))))

end Frame
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
