import TimeTravelZF.CounterNumeral
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}


/-- If renaming fixes slot zero but changes a numeral, moving to the
predecessor gives another such failure, one binder deeper. -/
def bad (f : Program 2) (k i r : Term n) :=
  Formula.conj (Internal.lower r (num i)) (.conj (Internal.lower (.unary .leftCode k) r)
    (.conj (.eq (act f k r .zero) .zero) (Formula.eq (Rename.entry f (num i) r k) (num i)).neg))

def roomOf (h : Proof Δ (bad f k i r)) : Room Δ (num i) r k :=
  ⟨.conjLeft h,.conjLeft (.conjRight h)⟩

def slotOf (h : Proof Δ (bad f k i r)) : Proof Δ (.eq (act f k r .zero) .zero) :=
  .conjLeft (.conjRight (.conjRight h))

def wrong (h : Proof Δ (bad f k i r)) : Proof Δ (Formula.eq (Rename.entry f (num i) r k) (num i)).neg :=
  .conjRight (.conjRight (.conjRight h))

def change (h : Proof Δ (bad f k i r)) (a : Proof Δ (.eq i j)) (b : Proof Δ (.eq r t)) :
    Proof Δ (bad f k j t) := by
  have e := mapOne numeralZF a
  have room := roomOf h
  have slot := (mapThree (underBinders f) (.refl .zero)
    (mapTwo .sub (.refl (.unary .leftCode k)) b.symmEq) (.refl (.unary .rightCode k))).eqTrans (slotOf h)
  refine .conjIntro (replaceBound b e room.fits) (.conjIntro (replaceBound (.refl _) b room.cap)
    (.conjIntro slot (.impIntro (.impElim (PRA.under _ (wrong h)) ?_))))
  exact (PRA.under _ (entryEq f k e b)).eqTrans (assumeEq.eqTrans (PRA.under _ e.symmEq))

def atZero (h : Proof Δ (bad f k .zero r)) : Proof Δ .falsum :=
  .impElim (wrong h) ((entryEq f k zeroEq (.refl r)).eqTrans
    ((fixBase ((roomOf h).change zeroEq) (slotOf h)).eqTrans zeroEq.symmEq))

def fall (h : Proof Δ (bad f k (.unary .succ i) r)) :
    Proof Δ (bad f k i (.unary .pred r)) := by
  have room := (roomOf h).change (nextEq i)
  have sub := leftRoom room
  have slot := downMatch room (slotOf h) 0 (by decide)
  refine .conjIntro sub.fits (.conjIntro sub.cap (.conjIntro slot
    (.impIntro (.impElim (PRA.under _ (wrong h)) ?_))))
  have more : Room (Formula.eq (Rename.entry f (num i) (.unary .pred r) k) (num i) :: Δ)
      (block (num i) rel) r k := ⟨PRA.under _ room.fits, PRA.under _ room.cap⟩
  exact (entryEq f k (nextEq i) (.refl r)).eqTrans
    ((fixBlock more (PRA.under _ (slotOf h)) assumeEq).eqTrans (nextEq i).symmEq)

def descendBad (h : Proof Δ (bad f k i r)) :
    Proof Δ (bad f k (.unary .pred i) (.unary .pred r)) := by
  have nz : Proof Δ (nonzeroTerm i) :=
    .impIntro (atZero (change (PRA.under _ h) assumeEq (.refl _)))
  exact fall (change h (.impElim (zeroCases i) nz) (.refl _))

def afterDrops (f : Program 2) (k i r j : Term n) :=
  bad f k (.binary .sub i j) (.binary .sub r j)

def iterate (h : Proof Δ (bad f k i r)) : Proof Δ (afterDrops f k i r i) := by
  let A := afterDrops f (rise k) (rise i) (rise r) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.imp (.eq _ _) .falsum)))) ?_ ?_
    · simp only [A,afterDrops,bad,act,depth,num,Rename.entry,Rename.key,Internal.lower,Formula.neg,
        Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_ternary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact change h (subZero i).symmEq (subZero r).symmEq
    · simp only [A,afterDrops,bad,act,depth,num,Rename.entry,Rename.key,Internal.lower,Formula.neg,
        atSuccessor,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_ternary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (change (descendBad (f := f) (k := rise k)
        (i := .binary .sub (rise i) (.var 0)) (r := .binary .sub (rise r) (.var 0))
        (.logical (.premise .zero))) (subSucc _ _).symmEq (subSucc _ _).symmEq)
  simpa only [A,afterDrops,bad,act,depth,num,Rename.entry,Rename.key,Internal.lower,Formula.neg,
    Formula.instantiate,Formula.subst,Term.subst_unary,Term.subst_binary,Term.subst_ternary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all

def fixed (room : Room Δ (num i) r k) (slot : Proof Δ (.eq (act f k r .zero) .zero)) :
    Proof Δ (.eq (Rename.entry f (num i) r k) (num i)) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
  have fail : Proof ((Formula.eq (Rename.entry f (num i) r k) (num i)).neg :: Δ) (bad f k i r) :=
    .conjIntro (PRA.under _ room.fits) (.conjIntro (PRA.under _ room.cap)
      (.conjIntro (PRA.under _ slot) (.logical (.premise .zero))))
  exact atZero (change (iterate fail) (diffSelf _) (.refl _))

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
