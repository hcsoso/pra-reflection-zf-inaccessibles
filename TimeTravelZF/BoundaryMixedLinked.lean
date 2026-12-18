import TimeTravelZF.BoundaryTableNestedReturnDeliver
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

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Mixed

namespace Linked

def carrying (k : Nat) (policy : Program 3) (g i x z u j l A B c C D : Term n) :=
  let src := now k policy g i
  Formula.conj (Inputs.passes (check k policy) i g)
    (.conj (active k policy g i)
    (.conj (Internal.lower src.grade .one)
      (ChoiceBatch.linked k (header g).budget src.log src.board x z u j l A B c C D)))

def landed (k : Nat) (policy : Program 3) (g i x z u j l A B c C D : Term n) :=
  let src := now k policy g i
  let dst := now k policy g (.unary .succ i)
  let ref := Insertion.callRow k (header g) src x z u j l A B c C D
  Formula.conj (Inputs.passes (check k policy) (.unary .succ i) g)
    (.conj (active k policy g (.unary .succ i))
    (.conj (.eq dst.log ref.log)
    (.conj (.eq dst.board ref.board)
    (.conj (.eq dst.grade .one) (.eq dst.tape ref.tape)))))

def linkedReturn (old : Proof Δ (carrying k policy g i x z u j l A B c C D))
    (cmd : Proof Δ (atCall k policy driver g i))
    (arg : Proof Δ (.eq (.ternary driver i (reg k policy g i) g) (askTrip x z z j .one)))
    (credit : Proof Δ (Internal.lower c (.unary .succ .one))) :
    Proof Δ (landed k policy g i x z u j l A B c C D) := by
  let src := now k policy g i
  let t := reg k policy g i
  have status := Proof.conjRight (Proof.conjRight old)
  have pos := positiveOf (extendBound credit (incBound (fitOfGap (zeroAdd .one))))
  have link := ChoiceBatch.unpack (Proof.conjRight status)
  have guard := link.guards pos
  have enough := replaceBound (Reserve.amount l A c C).symmEq (.refl _) credit
  have le := Proof.conjLeft status
  have out := (emitTrip k arg).eqTrans (travelEq (.refl _) (.refl _) guard)
  have ok : Proof Δ (enabled k policy g i) := originalOK (.refl t) cmd
    (travelOK (src := src) (cfg := header g) out guard enough le)
  have eq := (succEq (Δ := Δ) k policy g i).eqTrans
    ((originalEq (.refl t) cmd k (fst g)).eqTrans (updateEq _ _ _ _))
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
  exact .conjIntro ((Inputs.yes (give ok)).eqTrans (.conjLeft old))
    (.conjIntro (.conjLeft (advanceSafe (.conjLeft (.conjRight old)) ok))
    (.conjIntro (leftField row)
    (.conjIntro ((rightField row).eqTrans (mapThree (Machine.Trip.pasteCode k) page (.refl _) args))
    (.conjIntro (gradeEq.eqTrans (leftField (rightField out))) tape))))

end Linked
end Mixed
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
