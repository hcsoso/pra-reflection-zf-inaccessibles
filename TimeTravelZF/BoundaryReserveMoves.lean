import TimeTravelZF.BoundaryReserveStep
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

def changeControl (r : Term n)
    (old : Data Δ k N h u i E F p (Target.body d g m a) j z c C D l f L) :
    Data Δ k N h u i E F p (Target.body d g m r) j z c C D l f L := by
  have ds : Proof Δ (.eq (fst (Target.body d g m r)) (fst (Target.body d g m a))) :=
    (pairFields.left _ _).eqTrans (pairFields.left _ _).symmEq
  have len := (widthEq (Δ := Δ) k (Target.body d g m r)).eqTrans
    ((mapTwo .add (.refl _) (mapOne Lists.size ds)).eqTrans (widthEq _ _).symmEq)
  have ms (t : Term n) : Proof Δ (.eq (companions (Target.body d g m t)) m) :=
    (mapOne .leftCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  have gs (t : Term n) : Proof Δ (.eq (fst (snd (Target.body d g m t))) g) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have move {y v : Term n} (hit : Proof Δ (Return.ordinary k (Target.body d g m a) y v)) :
      Proof Δ (Return.ordinary k (Target.body d g m r) y v) := by
    have le := ordinaryBound hit
    exact (Return.readEq _ le).eqTrans ((mapTwo Lists.lookup ds (.refl _)).eqTrans
      ((Return.readEq _ le).symmEq.eqTrans hit))
  exact ⟨old.past, changeMem ((ms r).eqTrans (ms a).symmEq) old.mark, move old.key,
    move old.marker, old.seen, old.domain, old.graph, replaceBound len.symmEq (.refl _) old.hj,
    replaceBound len.symmEq (.refl _) old.hl, replaceBound len.symmEq (.refl _) old.hf,
    changeMem (mapOne .leftCode ((gs r).eqTrans (gs a).symmEq)) old.selfLink, old.credit⟩

def series (a : Term n) (n : Nat) (old : Data Δ k N h u i E F p b j z c C D l f L) :
    Data Δ k N h u i E F (Series.logAt k N p b a n) (Series.body k N p b a n) j z c C D l f L := by
  induction n with
  | zero => exact old
  | succ n ih => exact birth _ _ _ _ ih

def drawn (k : Nat) (N h u i E F p b j z c C D l f L t a : Term n) (n : Nat) :=
  let tape := Series.tapeAt k t a (n+1)
  Formula.conj (.eq (.binary (game k).legal N tape) .one)
    (.conj (.eq (resultAt k N tape) (.unary .succ (Series.stateAt k N p b a (n+1))))
      (state k N h u i E F (Series.logAt k N p b a (n+1))
        (Series.body k N p b a (n+1)) j z c C D l f L))

def draw (n : Nat) (prev : Proof Δ (.eq (resultAt k N t)
      (.unary .succ (Target.board p d g m (.unary .succ r) s))))
    (hi : Proof Δ (Internal.lower (.numeral k) a))
    (old : Proof Δ (state k N h u i E F p (chargedBody d g m (.unary .succ r) s) j z c C D l f L)) :
    Proof Δ (drawn k N h u i E F p (chargedBody d g m r s) j z c C D l f L t a n) := by
  have step := Series.runEq prev hi n
  exact .conjIntro (legal step) (.conjIntro step
    (pack (series a (n+1) (changeControl (pair r s) (unpack old)))))

def shiftedState (k : Nat) (N h u i E F p b j z c C D l f v q H : Term n) :=
  state k N h u i E F p (output k v b q) (image k v j) (image k v z)
    (remaining c q) (translated k v C) (translated k v D) (image k v l) (image k v f) H

/-- The credit lower bound comes from the actual travel key. -/
def travel (prev : Proof Δ (.eq (resultAt k N t) (.unary .succ (pair p b))))
    (guard : Return.Guards Δ k N p b x y s r a d v g w)
    (old : Proof Δ (state k N h u i E F p b j z c C D l f L))
    (enough : Proof Δ (Internal.lower (Return.credit a) (.unary .succ H)))
    (le : Proof Δ (Internal.lower L H)) :
    let tape := firstTape k t x y s r
    let q := fields a d g r y
    Proof Δ (.conj (.eq (.binary (game k).legal N tape) .one)
      (.conj (.eq (resultAt k N tape) (.unary .succ (pair p (output k v b q))))
        (shiftedState k N h u i E F p b j z c C D l f v q H))) := by
  have step := Return.extend prev guard
  have cut : Proof Δ (.eq (cap (fields a d g r y)) (.unary .pred (Return.credit a))) :=
    mapOne .pred (paidFields _ _ _ _ (.refl _))
  exact .conjIntro (legal step) (.conjIntro step
    (pack (shift v (unpack old) (replaceBound cut.symmEq (.refl _) (prevAllowance enough)) le)))

end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
