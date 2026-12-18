import TimeTravelZF.BoundaryGenerateGuard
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

def miss {P Q : Formula n} (h : Proof Δ P) : Proof Δ (.imp P.neg Q) :=
  .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))

def skip {P Q : Formula n} (h : Proof Δ Q) : Proof Δ (.imp P.neg Q) :=
  .impIntro (PRA.under _ h)

def orMap {P Q U V : Formula n} (h : Proof Δ (.imp P.neg Q))
    (left : Proof Δ (.imp P U)) (right : Proof Δ (.imp Q V)) :
    Proof Δ (.imp U.neg V) :=
  casesOf h (miss (.impElim (PRA.under _ left) (.logical (.premise .zero))))
    (skip (.impElim (PRA.under _ right) (.logical (.premise .zero))))

def chooseRight (h : Proof Δ (nonzeroTerm x)) (a b : Term n) :
    Proof Δ (.eq (.ternary .ifZero x a b) b) :=
  (mapThree .ifZero (.impElim (zeroCases _) h) (.refl _) (.refl _)).eqTrans (succBranch _ _ _)

def drawMode (eq : Proof Δ (.eq R (compute k a v z))) (op : Proof Δ (.eq (opcode z) .zero)) :
    Proof Δ (.eq R (.ternary .ifZero (grade z) (drawWord k a v (raw z)) (pairWord k a v (raw z)))) :=
  eq.eqTrans ((mapThree .ifZero op (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def first (eq : Proof Δ (.eq R (compute k a v z))) (op : Proof Δ (.eq (opcode z) .zero))
    (mode : Proof Δ (.eq (grade z) .zero)) :
    Proof Δ (.eq R (drawWord k a v (raw z))) :=
  (drawMode eq op).eqTrans ((mapThree .ifZero mode (.refl _) (.refl _)).eqTrans (zeroBranch _ _))

def paired (eq : Proof Δ (.eq R (compute k a v z))) (op : Proof Δ (.eq (opcode z) .zero))
    (mode : Proof Δ (.eq (grade z) .one)) :
    Proof Δ (.eq R (pairWord k a v (raw z))) :=
  (drawMode eq op).eqTrans (chooseRight (liveEq mode.symmEq (.succNotZero _)) _ _)

def second (eq : Proof Δ (.eq R (compute k a v z))) (op : Proof Δ (.eq (opcode z) .one)) :
    Proof Δ (.eq R (resetWord k a v (raw z))) := by
  have nz := liveEq op.symmEq (.succNotZero .zero)
  have lo := (mapOne .pred op).eqTrans (predSucc .zero)
  exact eq.eqTrans ((chooseRight nz _ _).eqTrans
    ((mapThree .ifZero lo (.refl _) (.refl _)).eqTrans (zeroBranch _ _)))

def third (eq : Proof Δ (.eq R (compute k a v z)))
    (op : Proof Δ (nonzeroTerm (.unary .pred (opcode z)))) :
    Proof Δ (.eq R (tripWord k v (raw z) (grade z))) := by
  have nz : Proof Δ (nonzeroTerm (opcode z)) :=
    .impIntro (.impElim (PRA.under _ op) ((mapOne .pred assumeEq).eqTrans predZero))
  exact eq.eqTrans ((chooseRight nz _ _).eqTrans (chooseRight op _ _))

def generatedStep (eq : Proof Δ (.eq R (compute k a v z)))
    (guard : Proof Δ (commandGuard k (config a) (decode v) (raw z) z)) :
    Proof Δ (History.transition k (config a) (decode v) (decode R) (raw z)) := by
  let t := raw z
  let draw := Formula.conj (.eq (opcode z) .zero) (drawOptions k (decode v) (grade z) (fst (fst (fst t)))
      (snd (fst (fst t)))
      (fst (snd (fst t)))
      (snd (snd (fst t)))
      (fst (fst (snd t)))
      (snd (fst (snd t)))
      (fst (snd (snd t)))
      (fst (snd (snd (snd t))))
      (snd (snd (snd (snd t)))))
  let reset := Formula.conj (.eq (opcode z) .one) (resetGuard k (config a) (decode v) (fst (fst t)) (snd (fst t)) (fst (snd t)) (fst (snd (snd t))) (snd (snd (snd t))))
  let trip := Formula.conj (nonzeroTerm (.unary .pred (opcode z)))
    (travelGuard k (config a) (decode v) (fst (fst (fst t)))
      (snd (fst (fst t)))
      (fst (snd (fst t)))
      (snd (snd (fst t)))
      (fst (fst (snd t)))
      (snd (fst (snd t)))
      (fst (snd (snd t)))
      (fst (snd (snd (snd t))))
      (snd (snd (snd (snd t)))) (grade z))
  refine orMap guard (.impIntro ?_) (.impIntro ?_)
  · have cur : Proof (draw :: Δ) draw := .logical (.premise .zero)
    refine orMap (.conjRight cur) (.impIntro ?_) (.impIntro ?_)
    · have h := Proof.conjLeft cur
      exact .conjIntro (.conjLeft (.conjRight (.logical (.premise .zero))))
        (.conjIntro (.conjRight (.conjRight (.logical (.premise .zero))))
          (decodeEq (first (PRA.under _ (PRA.under _ eq)) (PRA.under _ h)
            (.conjLeft (.logical (.premise .zero))))))
    · have h := Proof.conjLeft cur
      exact .conjIntro (.conjLeft (.conjRight (.logical (.premise .zero))))
        (.conjIntro (.conjRight (.conjRight (.logical (.premise .zero))))
          (decodeEq (paired (PRA.under _ (PRA.under _ eq)) (PRA.under _ h)
            (.conjLeft (.logical (.premise .zero))))))
  · let other := Formula.imp reset.neg trip
    have alt : Proof (other :: Δ) other := .logical (.premise .zero)
    refine orMap alt (.impIntro ?_) (.impIntro ?_)
    · have cur : Proof (reset :: other :: Δ) reset := .logical (.premise .zero)
      exact .conjIntro (.conjLeft (.conjRight cur)) (.conjIntro (.conjRight (.conjRight cur))
        (decodeEq (second (PRA.under _ (PRA.under _ eq)) (.conjLeft cur))))
    · have cur : Proof (trip :: other :: Δ) trip := .logical (.premise .zero)
      exact tripChecked (.conjRight cur) (third (PRA.under _ (PRA.under _ eq)) (.conjLeft cur))

end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
