import TimeTravelZF.BoundaryGenerateTable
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

variable {src : Row n} {cfg : Header n}

def drawGuard (k : Nat) (src : Row n) (d g m r s a i f x : Term n) :=
  Formula.conj (.eq src.board (chargedBody d g m (.unary .succ r) s))
    (.eq (.binary (Machine.plan k) (chargedBody d g m r s) a) (.unary .succ (tag i f x)))

def resetGuard (k : Nat) (cfg : Header n) (src : Row n) (d g m s x : Term n) :=
  Formula.conj (.eq src.board (Target.body d g m s))
    (.eq (.ternary (Machine.descendCode k) cfg.budget (pair src.log src.board) x)
      (.unary .succ (Target.board src.log d g m cfg.budget (.unary .succ x))))

def travelGuard (k : Nat) (cfg : Header n) (src : Row n) (x y s r a d v g w H : Term n) :=
  Formula.conj (mem (companions src.board) (pair x y))
    (.conj (Return.ordinary k src.board x a)
    (.conj (Return.ordinary k src.board s d)
    (.conj (.eq (.unary Machine.Trip.flag d) .one)
    (.conj (slot src.log (Return.tick d) v)
    (.conj (Return.ordinary k v r g)
    (.conj (slot (Return.history d) r w)
    (.conj (.eq (Return.credit g) cfg.budget)
    (.conj (Return.same src.board w x)
    (.conj (.eq (Return.tick g) (Return.tick a))
    (.conj (Internal.lower (Return.credit a) (.unary .succ H))
      (Internal.lower src.grade H)))))))))))

def tripChecked (guard : Proof Δ (travelGuard k cfg src x y s r a d v g w H))
    (e : Proof Δ (.eq R (encode (returned k src x y s r a d v g H)))) :
    Proof Δ (returning k cfg src (decode R) x y s r a d v g w) := by
  have eq : Proof Δ (.eq (decode R).grade H) :=
    leftField (rightField (rightField (rightField e)))
  have rows : Proof Δ (matchesRow (decode R) (returned k src x y s r a d v g (decode R).grade)) :=
    decodeEq (e.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode eq.symmEq (.refl _))))))
  have h1 := Proof.conjRight guard
  have h2 := Proof.conjRight h1
  have h3 := Proof.conjRight h2
  have h4 := Proof.conjRight h3
  have h5 := Proof.conjRight h4
  have h6 := Proof.conjRight h5
  have h7 := Proof.conjRight h6
  have h8 := Proof.conjRight h7
  have h9 := Proof.conjRight h8
  have h10 := Proof.conjRight h9
  exact .conjIntro (.conjLeft guard)
    (.conjIntro (.conjLeft h1)
    (.conjIntro (.conjLeft h2)
    (.conjIntro (.conjLeft h3)
    (.conjIntro (.conjLeft h4)
    (.conjIntro (.conjLeft h5)
    (.conjIntro (.conjLeft h6)
    (.conjIntro (.conjLeft h7)
    (.conjIntro (.conjLeft h8)
    (.conjIntro (.conjLeft h9)
    (.conjIntro (replaceBound (.refl _) (mapOne .succ eq.symmEq) (.conjLeft h10))
    (.conjIntro (replaceBound (.refl _) eq.symmEq (.conjRight h10)) rows)))))))))))

def drawOptions (k : Nat) (src : Row n) (H d g m r s a i f x : Term n) :=
  Formula.imp (Formula.conj (.eq H .zero) (drawGuard k src d g m r s a i f x)).neg
    (.conj (.eq H .one) (.conj (.eq src.board (chargedBody d g m (.unary .succ r) s))
      (Internal.lower (.numeral k) a)))

def commandGuard (k : Nat) (cfg : Header n) (src : Row n) (t z : Term n) :=
  let draw := drawOptions k src (grade z) (fst (fst (fst t)))
    (snd (fst (fst t)))
    (fst (snd (fst t)))
    (snd (snd (fst t)))
    (fst (fst (snd t)))
    (snd (fst (snd t)))
    (fst (snd (snd t)))
    (fst (snd (snd (snd t))))
    (snd (snd (snd (snd t))))
  let reset := resetGuard k cfg src (fst (fst t))
    (snd (fst t))
    (fst (snd t))
    (fst (snd (snd t)))
    (snd (snd (snd t)))
  let trip := travelGuard k cfg src (fst (fst (fst t)))
    (snd (fst (fst t)))
    (fst (snd (fst t)))
    (snd (snd (fst t)))
    (fst (fst (snd t)))
    (snd (fst (snd t)))
    (fst (snd (snd t)))
    (fst (snd (snd (snd t))))
    (snd (snd (snd (snd t)))) (grade z)
  Formula.imp (Formula.conj (.eq (opcode z) .zero) draw).neg
    (.imp (Formula.conj (.eq (opcode z) .one) reset).neg
      (.conj (nonzeroTerm (.unary .pred (opcode z))) trip))

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
