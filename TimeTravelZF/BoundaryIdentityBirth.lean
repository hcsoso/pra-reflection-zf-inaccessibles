import TimeTravelZF.BoundaryIdentityPaste
import TimeTravelZF.TripAgreementProofTreeDepthColorBirth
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

namespace Identity
open Travel.Agreement.ProofTree.Depth
variable {T U V M O W X Y Z I : Term n}

open Travel.Inputs.Archive
namespace Picture

def appendLog (x : Term n) (ok : Proof Δ (recordAt k p b a)) :
    Proof Δ (recordAt k (savedPage p x) b a) := by
  have old := Inputs.available (.conjLeft ok)
  have saved := Travel.Birth.old (Source.cell x .zero) old
  exact .conjIntro (Grid.inside saved) (movePage (Inputs.value saved).symmEq (.conjRight ok))

def retain (N p c i f e : Term n) (old : Proof Δ (recordAt k p b a)) :
    Proof Δ (recordAt k (savedPage p b) (afterBirth k N p b c (tag i f e)) a) := by
  have saved := appendLog b old
  refine .conjIntro (.conjLeft saved) (build ?_)
  intro P j lt
  have src := read (PRA.under P (.conjRight saved)) lt
  have hx := Proof.conjLeft (.conjRight src)
  have hy := replaceBound (widthAfter k N p b c i f e).symmEq (.refl _) (withinNext hx)
  exact .conjIntro (.conjLeft src) (.conjIntro hy (Ledger.transitive (.conjRight (.conjRight src))
    (Identity.intro hx hy (keep hx (Frame.birthSlot N p c i f e)))))

def fresh (k : Nat) (N p b c i f e : Term n) :
    Proof Δ (recordAt k (savedPage p b) (afterBirth k N p b c (tag i f e))
      (record N p (width k b) i f)) := by
  have time := Return.tickEq (Δ := Δ) N p (width k b) i f
  have hist := Return.historyEq (Δ := Δ) N p (width k b) i f
  have past : Proof Δ (Travel.slot (savedPage p b) (Return.tick (record N p (width k b) i f)) b) :=
    (mapTwo Lists.lookup (extendEq (Source.cell b .zero) p).symmEq time).eqTrans
      (Travel.Birth.last p b)
  refine .conjIntro (Grid.inside past) (movePage (Inputs.value past).symmEq (build ?_))
  intro P j lt
  have pos := replaceBound ((mapOne Lists.size (PRA.under P hist)).eqTrans (Travel.Birth.rangeSize _))
    (.refl _) lt
  have idx := Inputs.value ((mapTwo Lists.lookup (PRA.under P hist) (.refl j)).eqTrans
    (Travel.Agreement.rangeSlot pos))
  have hy := replaceBound (widthAfter k N p b c i f e).symmEq (.refl _) (withinNext pos)
  have same := Identity.intro pos hy (keep pos (Frame.birthSlot N p c i f e))
  exact .conjIntro pos (.conjIntro (replaceBound (.refl _) (mapOne .succ idx.symmEq) hy)
    (Ledger.transitive same (Ledger.reflex _ idx.symmEq)))

def birth (N c i f e : Term n) (old : Proof Δ (all k p b)) :
    Proof Δ (all k (savedPage p b) (afterBirth k N p b c (tag i f e))) := by
  refine collect ?_
  intro P a hit
  have dots := (sameDots (Δ := P :: Δ) k N p b c i f e).eqTrans (appendEq _ _ _ _ _ _ _ _)
  have src := changeMem ((extendEq _ _).eqTrans dots.symmEq) hit
  refine Color.Picture.splitLast src ?_ ?_
  · exact retain N p c i f e (get (PRA.under _ (PRA.under P old)) (Travel.Reindex.search assumeEq))
  · exact change (Proof.symmEq assumeEq) (fresh _ _ _ _ _ _ _ _)

end Picture

def extendBoard (x : Term n) (ok : Proof Δ (board k p b)) :
    Proof Δ (board k (savedPage p x) b) := by
  refine .conjIntro (.conjLeft ok) (Picture.collect ?_)
  intro P a hit
  exact Picture.appendLog x (Picture.get (PRA.under P (.conjRight ok)) (Travel.Reindex.search hit))

def givePage (ok : Proof Δ (board k p b)) :
    Proof Δ (Entries.valid (Inputs.Test.code (boardSchema k)) p b) := by
  rw [← boardInst] at ok
  exact (Inputs.Test.correct _ (boardFree k)).give ok

def collectPages (step : ∀ {P : Formula n} {u : Term n}, Proof (P :: Δ) (mem p u) →
    Proof (P :: Δ) (board k p u)) : Proof Δ (archive k p) :=
  Entries.build (.impIntro (givePage (step (Color.slotMem (Inputs.available assumeEq)))))

def boardEq (eq : Proof Δ (.eq b u)) (ok : Proof Δ (board k p b)) :
    Proof Δ (board k p u) := by
  rw [← boardInst]
  exact (Inputs.Test.correct _ (boardFree k)).take
    ((mapTwo (Inputs.Test.code (boardSchema k)) eq.symmEq (.refl _)).eqTrans (givePage ok))

def store (ok : Proof Δ (state k p b)) : Proof Δ (archive k (savedPage p b)) := by
  refine collectPages ?_
  intro P u hit
  refine Color.Picture.splitLast (changeMem (extendEq _ _) hit) ?_ ?_
  · exact extendBoard b (page (PRA.under _ (PRA.under P (.conjRight ok))) (Travel.Reindex.search assumeEq))
  · exact boardEq assumeEq (extendBoard b (PRA.under _ (PRA.under P (.conjLeft ok))))

def append (N c i f e : Term n) (ok : Proof Δ (state k p b)) :
    Proof Δ (state k (savedPage p b) (afterBirth k N p b c (tag i f e))) :=
  .conjIntro (.conjIntro (birth _ _ _ _ _ _ (.conjLeft (.conjLeft ok)))
    (Picture.birth _ _ _ _ _ (.conjRight (.conjLeft ok)))) (store ok)

end Identity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
