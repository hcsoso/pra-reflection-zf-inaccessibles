import TimeTravelZF.BoundaryCommandDraw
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

def travelTicket (x y s r a d v g w H : Term n) :=
  ticket (.unary .succ .one) H (nine x y s r a d v g w)

def travelOK (out : Proof Δ (.eq z (travelTicket x y s r a d v g w H)))
    (guard : Return.Guards Δ k cfg.budget src.log src.board x y s r a d v g w)
    (enough : Proof Δ (Internal.lower (Return.credit a) (.unary .succ H)))
    (le : Proof Δ (Internal.lower src.grade H)) :
    Proof Δ (commandGuard k cfg src (raw z) z) := by
  have data := rightField (rightField out)
  have e0 := (leftField (leftField (leftField data)))
  have e1 := (rightField (leftField (leftField data)))
  have e2 := (leftField (rightField (leftField data)))
  have e3 := (rightField (rightField (leftField data)))
  have e4 := (leftField (leftField (rightField data)))
  have e5 := (rightField (leftField (rightField data)))
  have e6 := (leftField (rightField (rightField data)))
  have e7 := (leftField (rightField (rightField (rightField data))))
  have e8 := (rightField (rightField (rightField (rightField data))))
  have limit := leftField (rightField out)
  have opcodeEq := (mapOne .pred (leftField out)).eqTrans (predSucc .one)
  have mark := (mapTwo Lists.member (.refl _) (mapTwo .pairCode e0 e1)).eqTrans guard.companion
  have key := (mapTwo (Machine.ordinary k) (.refl _) e0).eqTrans
    (guard.key.eqTrans (mapOne .succ e4).symmEq)
  have marker := (mapTwo (Machine.ordinary k) (.refl _) e2).eqTrans
    (guard.marker.eqTrans (mapOne .succ e5).symmEq)
  have roof := (mapOne Machine.Trip.flag e5).eqTrans guard.roof
  have past := (mapTwo Lists.lookup (.refl _) (mapOne Machine.Trip.tick e5)).eqTrans
    (guard.past.eqTrans (mapOne .succ e6).symmEq)
  have pivot := (mapTwo (Machine.ordinary k) e6 e3).eqTrans
    (guard.pivot.eqTrans (mapOne .succ e7).symmEq)
  have seen := (mapTwo Lists.lookup (mapOne Machine.Trip.history e5) e3).eqTrans
    (guard.image.eqTrans (mapOne .succ e8).symmEq)
  have full := (mapOne Machine.Trip.credit e7).eqTrans guard.full
  have same := (mapTwo Lists.member (.refl _) (mapTwo .pairCode e8 e0)).eqTrans guard.identified
  have stamp := (mapOne Machine.Trip.tick e7).eqTrans
    (guard.time.eqTrans (mapOne Machine.Trip.tick e4).symmEq)
  have cut := replaceBound (mapOne Machine.Trip.credit e4).symmEq (mapOne .succ limit).symmEq enough
  exact skip (skip (.conjIntro (liveEq opcodeEq.symmEq (.succNotZero .zero))
    (.conjIntro mark (.conjIntro key (.conjIntro marker (.conjIntro roof (.conjIntro past
      (.conjIntro pivot (.conjIntro seen (.conjIntro full (.conjIntro same (.conjIntro stamp
        (.conjIntro cut (replaceBound (.refl _) limit.symmEq le))))))))))))))

def atDot (k : Nat) (b x : Term n) := Term.unary .pred (.binary (Machine.ordinary k) b x)
def atIndex (p i : Term n) := Term.unary .pred (.binary Lists.lookup p i)

/-- Travel uses four addresses and the new grade. Recover both dot
records, the old board, its pivot and the saved position by lookup. -/
def issueTravel (k : Nat) (p b t H : Term n) :=
  let x := fst t
  let y := fst (snd t)
  let s := fst (snd (snd t))
  let r := snd (snd (snd t))
  let d := atDot k b s
  let v := atIndex p (Return.tick d)
  travelTicket x y s r (atDot k b x) d v (atDot k v r) (atIndex (Return.history d) r) H

def readDot (eb : Proof Δ (.eq B b)) (ex : Proof Δ (.eq E x))
    (hit : Proof Δ (Return.ordinary k b x a)) :
    Proof Δ (.eq (atDot k B E) a) :=
  (mapOne .pred ((mapTwo (Machine.ordinary k) eb ex).eqTrans hit)).eqTrans (predSucc _)

def readSlot (ep : Proof Δ (.eq B p)) (ex : Proof Δ (.eq E x)) (hit : Proof Δ (slot p x a)) :
    Proof Δ (.eq (atIndex B E) a) :=
  (mapOne .pred ((mapTwo Lists.lookup ep ex).eqTrans hit)).eqTrans (predSucc _)

def travelEq (args : Proof Δ (.eq t (addr x y s r)))
    (bound : Proof Δ (.eq L H))
    (guard : Return.Guards Δ k N p b x y s r a d v g w) :
    Proof Δ (.eq (issueTravel k p b t L) (travelTicket x y s r a d v g w H)) := by
  have X := leftField args
  have Y := leftField (rightField args)
  have S := leftField (rightField (rightField args))
  have R := rightField (rightField (rightField args))
  have key := readDot (.refl _) X guard.key
  have marker := readDot (.refl _) S guard.marker
  have old := readSlot (.refl _) (mapOne Machine.Trip.tick marker) guard.past
  have pivot := readDot old R guard.pivot
  have seen := readSlot (mapOne Machine.Trip.history marker) R guard.image
  exact mapTwo .pairCode (.refl _) (mapTwo .pairCode bound
    (mapTwo .pairCode (mapTwo .pairCode (mapTwo .pairCode X Y) (mapTwo .pairCode S R))
      (mapTwo .pairCode (mapTwo .pairCode key marker) (mapTwo .pairCode old (mapTwo .pairCode pivot seen)))))

end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
