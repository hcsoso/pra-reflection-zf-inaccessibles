import TimeTravelZF.BoundaryTape
import TimeTravelZF.BoundaryReduction
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable {n : Nat} {Δ : List (Formula n)}
variable {N h s i p t a b : Term n}

open Zero.PR Script.Scan Pairing

structure Boards where
  seed : Program 1
  oldDraw : Program 3
  oldTrip : Program 3
  init : Program 1
  draw : Program 3
  down : Program 3
  trip : Program 3

def boards : Boards := ⟨seedCode,boardMoves.d,boardMoves.t,Machine.init 0,
  Machine.drawCode 0,Machine.descendCode 0,Machine.travelCode 0⟩

def twoRoofs : Term n := .binary .nodeCode .one (.binary .nodeCode .one .zero)

def roofEq (N p : Term n) :
    Proof Δ (.eq (.binary (fixedBatch [Birth.roof 0,.roof 0]) N p) twoRoofs) := by
  let xs : Fin 2 → Term n := Fin.cases N (Fin.cases p Fin.elim0)
  exact binaryComp .nodeCode _ _ xs (numeralEquation xs 1)
    (binaryComp .nodeCode _ _ xs (numeralEquation xs 1) (numeralEquation xs 0))

def blockCong (op : Program 3) (N s : Term n) (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (block op N s a) (block op N s b)) :=
  mapTwo (Lists.fold rightCode (blockStep op)) e (.refl _)

namespace Boards
variable (B : Boards)

def pairing : Pairing := ⟨B.seed,B.oldDraw,B.oldTrip,B.init,Machine.choose B.draw B.down B.trip⟩

def beginAt (N : Term n) :=
  use B.draw (.unary .succ N) (.unary .succ (.unary B.init (.unary .succ N))) twoRoofs

def lowerAt (N y a : Term n) := use B.down (.unary .succ N) y (.unary .leftCode a)
def drawAt (N x y a : Term n) := use B.draw (.unary .succ N) y (batchAt (.unary .pred x) a)
def tripAt (N y a : Term n) := use B.trip (.unary .succ N) y (address a)

def beginEq (N p : Term n) :
    Proof Δ (.eq (B.pairing.second N p) (B.beginAt N)) := by
  let s := Term.unary .succ (.unary B.init (.unary .succ N))
  have eq := Action.draw.step (Δ := Δ) B.draw B.down B.trip (.unary .succ N) s twoRoofs
    (.succNotZero _)
  exact (mapThree B.pairing.move (mapTwo .nodeCode (.refl .zero) (roofEq N p))
    (.refl s) (.refl (.unary .succ N))).eqTrans eq

variable {x y : Term n}

def tripEq (N y a : Term n) (live : Proof Δ (nonzeroTerm y)) :
    Proof Δ (.eq (block B.pairing.move (.unary .succ N) y (.unary tripTape a))
      (B.tripAt N y a)) :=
  (blockCong _ _ _ (tripTapeEq a)).eqTrans
    (Action.travel.blockStepEq B.draw B.down B.trip _ _ _ _ (nilBlock _ _ _) live)

def drawEq (N x y a : Term n) (live : Proof Δ (nonzeroTerm y))
    (h : Proof Δ (Formula.eq (counterOf (.unary .pred x)) .one).neg) :
    Proof Δ (.eq (block B.pairing.move (.unary .succ N) y (.binary drawTape (.unary .pred x) a))
      (B.drawAt N x y a)) :=
  (blockCong _ _ _ (drawTapeEq _ a .zero (.inr ⟨h,.refl _⟩))).eqTrans
    (Action.draw.blockStepEq B.draw B.down B.trip _ _ _ _ (nilBlock _ _ _) live)

def doubleEq (N x y a : Term n) (live : Proof Δ (nonzeroTerm y))
    (h : Proof Δ (.eq (counterOf (.unary .pred x)) .one))
    (low : Proof Δ (nonzeroTerm (B.lowerAt N y a))) :
    Proof Δ (.eq (block B.pairing.move (.unary .succ N) y (.binary drawTape (.unary .pred x) a))
      (B.drawAt N x (B.lowerAt N y a) a)) := by
  have step : Proof Δ (.eq (block B.pairing.move (.unary .succ N) y (descent a))
      (B.lowerAt N y a)) :=
    Action.descend.blockStepEq B.draw B.down B.trip _ _ _ _ (nilBlock _ _ _) live
  exact (blockCong _ _ _ (drawTapeEq _ a (descent a) (.inl ⟨h,.refl _⟩))).eqTrans
    (Action.draw.blockStepEq B.draw B.down B.trip _ _ _ _ step low)

structure Simulation (rel : Program 3) where
  start : ∀ {n : Nat} {Δ : List (Formula n)} (b : Term n),
    let N := Term.unary .succ b
    Proof Δ (linked rel N (B.pairing.first N) (B.beginAt N))
  draw : ∀ {n : Nat} {Δ : List (Formula n)} (b x y a : Term n),
    let N := Term.unary .succ b
    let u := use B.oldDraw N x a
    Proof Δ (nonzeroTerm x) → Proof Δ (linked rel N x y) → Proof Δ (nonzeroTerm u) →
    Proof Δ (Formula.eq (counterOf (.unary .pred x)) .one).neg →
    Proof Δ (linked rel N u (B.drawAt N x y a))
  refill : ∀ {n : Nat} {Δ : List (Formula n)} (b x y a : Term n),
    let N := Term.unary .succ b
    let u := use B.oldDraw N x a
    let z := B.lowerAt N y a
    Proof Δ (nonzeroTerm x) → Proof Δ (linked rel N x y) → Proof Δ (nonzeroTerm u) →
    Proof Δ (.eq (counterOf (.unary .pred x)) .one) →
    Proof Δ (nonzeroTerm z) × Proof Δ (linked rel N u (B.drawAt N x z a))
  trip : ∀ {n : Nat} {Δ : List (Formula n)} (b x y a : Term n),
    let N := Term.unary .succ b
    let u := use B.oldTrip N x a
    Proof Δ (nonzeroTerm x) → Proof Δ (linked rel N x y) → Proof Δ (nonzeroTerm u) →
    Proof Δ (linked rel N u (B.tripAt N y a))

def Simulation.rules {B : Boards} {rel : Program 3} (H : B.Simulation rel) :
    B.pairing.Rules rel where
  start := by
    intro n Δ b p N
    exact linkEq (.refl _) (B.beginEq N p) (H.start b)
  trip := by
    intro n Δ b x y a N live prev out
    exact linkEq (.refl _) (B.tripEq N y a (.conjLeft prev)) (H.trip b x y a live prev out)
  draw := by
    intro n Δ b x y a N live prev out
    let P := Formula.eq (counterOf (.unary .pred x)) .one
    refine TreeScan.Orient.split P ?_ ?_
    · have both := H.refill b x y a (PRA.under P live) (PRA.under P prev) (PRA.under P out) assumeEq
      exact linkEq (.refl _) (B.doubleEq N x y a (PRA.under P (.conjLeft prev)) assumeEq both.1) both.2
    · have h : Proof (P.neg :: Δ) P.neg := .logical (.premise .zero)
      exact linkEq (.refl _) (B.drawEq N x y a (PRA.under _ (.conjLeft prev)) h)
        (H.draw b x y a (PRA.under _ live) (PRA.under _ prev) (PRA.under _ out) h)

end Boards

def reduceBoards {rel : Program 3} (H : boards.Simulation rel) : systems.Local rel :=
  H.rules.localProof

end TimeTravelZF.Inaccessible.Deduction
