import TimeTravelZF.BoundaryCommandKey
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

/-- A regularity entry remembers the candidate X in the pivot's
history. The challenge supplies Z below Y at the same parameter slot. -/
structure Challenge (Δ : List (Formula n)) (k : Nat) (u b a v I X Y Z : Term n) where
  saved : Proof Δ (inBoard k u X)
  current : Proof Δ (inBoard k b Y)
  smaller : Proof Δ (inBoard k b Z)
  edge : Proof Δ (mem (down b) (pair Z Y))
  left : Proof Δ (Travel.slot (Return.history v) I X)
  right : Proof Δ (Travel.slot (Return.history a) I Y)
  pin : Proof Δ (.eq (pointer u) (.unary .succ X))

def crossed (d r y c t : Term n) (ch : Challenge Δ k u b a v I X Y Z) :
    Proof Δ (mem (down (restored k u b (fields a d v r y) c t)) (pair (image k u Z) X)) := by
  let q := fields a d v r y
  have link : Proof Δ (mem (glued k u b q) (pair X (image k u Y))) :=
    changeMem (links _ _ _ _ _ _ _ _) (catLeft _ (catRight _ (parameterHit k u ch.left ch.right)))
  exact changeMem (mapOne .rightCode (restoredGraph _ _ _ _ _ _))
    (mixed (rightBound u q ch.smaller) (rightBound u q ch.current) (leftBound b q ch.saved)
      (catLeft _ (rightArrow k u q ch.edge)) link)

def eligible (eq : Proof Δ (.eq t (output k u b (fields a d v r y))))
    (ch : Challenge Δ k u b a v I X Y Z) :
    Proof Δ (Frame.mayPin k t (image k u Z)) := by
  have ctl := controlEq (eq.eqTrans (outputEq _ _ _ _))
  have pin := (mapOne .rightCode ctl).eqTrans ch.pin
  have cand := (mapOne .pred pin).eqTrans (predSucc _)
  have same := eq.eqTrans (restoreEq k b (fields a d v r y) (PairRange.allPairs (controls u)).symmEq)
  have len := mapOne (Machine.width k) same
  have edges := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode same))
  have hit := crossed d r y (Frame.fuel u) (pointer u) ch
  exact .conjIntro (replaceBound len.symmEq (.refl _) (copyBound _ _ _ _ ch.smaller))
    (.impIntro (PRA.under _ ((mapTwo Lists.member edges
      (mapTwo .pairCode (.refl _) cand)).eqTrans hit)))

def afterTrip (k : Nat) (driver : Program 3) (g i x y s r a d u v H : Term n) :=
  let now := here k driver g i
  let later := here k driver g (.unary .succ i)
  Formula.conj (permitted k (compile k driver) g i)
    (.conj (current k (compile k driver) g (.unary .succ i))
      (.conj (.eq later.log now.log)
        (.conj (.eq later.grade H)
          (.conj (.eq later.tape (firstTape k now.tape x y s r))
            (.eq later.board (output k u now.board (fields a d v r y)))))))

def arrive (old : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askTrip x y s r H)))
    (guard : Return.Guards Δ k (header g).budget (here k driver g i).log
      (here k driver g i).board x y s r a d u v w)
    (enough : Proof Δ (Internal.lower (Return.credit a) (.unary .succ H)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade H)) :
    Proof Δ (afterTrip k driver g i x y s r a d u v H) := by
  have ok := trip cmd guard enough le
  have out := (emitTrip k cmd).eqTrans (travelEq (.refl _) (.refl _) guard)
  have eq := (nextEq (Δ := Δ) k (compile k driver) g i).eqTrans (updateEq _ _ _ _)
  have op := (mapOne .pred (leftField out)).eqTrans (predSucc .one)
  have written := Generate.third eq (liveEq op.symmEq (.succNotZero .zero))
  have data := rightField (rightField out)
  have xx := leftField (leftField (leftField data))
  have ss := leftField (rightField (leftField data))
  have yz := rightField (leftField (leftField data))
  have idx := rightField (rightField (leftField data))
  have address := mapTwo .pairCode xx (mapTwo .pairCode yz (mapTwo .pairCode ss idx))
  have tape := (rightField (rightField (rightField (rightField written)))).eqTrans
    (mapTwo (game k).snoc (.refl _) (mapTwo .nodeCode (.refl _) address))
  have key := leftField (leftField (rightField data))
  have marker := rightField (leftField (rightField data))
  have page := leftField (rightField (rightField data))
  have pivot := leftField (rightField (rightField (rightField data)))
  have args := mapTwo .pairCode key (mapTwo .pairCode marker
    (mapTwo .pairCode pivot (mapTwo .pairCode idx yz)))
  have row := leftField (leftField written)
  have gradeEq := leftField (rightField (rightField (rightField written)))
  exact .conjIntro ok (.conjIntro (nextCurrent old ok) (.conjIntro (leftField row)
    (.conjIntro (gradeEq.eqTrans (leftField (rightField out)))
      (.conjIntro tape ((rightField row).eqTrans (mapThree (Machine.Trip.pasteCode k) page (.refl _) args))))))

end Regularity
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
