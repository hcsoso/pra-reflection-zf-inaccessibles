import TimeTravelZF.CounterFixed
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}


/-- Only slot zero of a numeral is free. Its predecessor, if present,
is under a binder, so the action fixes that entire subformula. -/
def slots (x : Term n) : Rename.Slots n := fun _ => x
def result (i x : Term n) :=
  Term.ternary .ifZero i (shapeTerm 0 (slots x) (ZF.Omega.zero 0))
    (block (num (.unary .pred i)) (shapeTerm 0 (extend (slots x)) (ZF.Omega.successor 0 1)))

def matchesSlot (e : Proof Δ (.eq (act f k r .zero) x)) :
    Matches Δ f r k 1 Term.numeral (slots x) := by
  intro j lt
  match j with
  | 0 => exact e
  | j+1 => exact False.elim (by omega)

def downZero (f : Program 2) (room : Room Δ (block x y) r k) :
    Proof Δ (.eq (act f k (.unary .pred r) .zero) .zero) :=
  (mapThree (underBinders f) (.refl .zero) (room.deeper (bodySmaller _ _))
    (.refl _)).eqTrans (boundZero _ _ _)

def actNext (room : Room Δ (block (num i) rel) r k) (e : Proof Δ (.eq (act f k r .zero) x)) :
    Proof Δ (.eq (Rename.entry f (block (num i) rel) r k)
      (block (num i) (shapeTerm 0 (extend (slots x)) (ZF.Omega.successor 0 1)))) := by
  have m := (matchesSlot e).more (room.deeper (bodySmaller _ _))
  rw [extendNumerals] at m
  have below := downRoom room
  have prev := fixed (leftRoom room) (downZero f room)
  have h := (pureAction f).onTemplate (ZF.Omega.successor 0 1)
    (ZF.Omega.scoped_successor (by decide : 0 < 2) (by decide))
    (below.below (rightSmaller _ _ _)) m
  exact (atExists f _ _ _ room.fits).eqTrans (mapTwo .nodeCode (.refl _)
    ((atJoin f _ _ _ _ below.fits).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode prev h))))

def action (room : Room Δ (num i) r k) (e : Proof Δ (.eq (act f k r .zero) x)) :
    Proof Δ (.eq (Rename.entry f (num i) r k) (result i x)) := by
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · let P := Formula.eq i .zero
    have h : Proof (P :: Δ) P := assumeEq
    have room' : Room (P :: Δ) (num i) r k := ⟨PRA.under _ room.fits,PRA.under _ room.cap⟩
    have z := (mapOne numeralZF h).eqTrans zeroEq
    have v := (pureAction f).onTemplate (ZF.Omega.zero 0) (ZF.Omega.scoped_zero (by decide : 0 < 1))
      (room'.change z) (matchesSlot (PRA.under _ e))
    exact (entryEq f k z (.refl r)).eqTrans (v.eqTrans
      ((mapThree .ifZero h (.refl _) (.refl _)).eqTrans (zeroBranch _ _)).symmEq)
  · let P := Formula.eq i (.unary .succ (.unary .pred i))
    have h : Proof (P :: Δ) P := assumeEq
    have room' : Room (P :: Δ) (num i) r k := ⟨PRA.under _ room.fits,PRA.under _ room.cap⟩
    have z := (mapOne numeralZF h).eqTrans (nextEq _)
    have v := actNext (room'.change z) (PRA.under _ e)
    exact (entryEq f k z (.refl r)).eqTrans (v.eqTrans
      ((mapThree .ifZero h (.refl _) (.refl _)).eqTrans (succBranch _ _ _)).symmEq)

def liftStart (a : Term n) :
    Proof Δ (.eq (.unary formulaLift a) (Rename.entry liftIndex a a (Rename.key a .zero))) := by
  let xs : Fin 1 → Term n := Fin.cases a Fin.elim0
  exact (binaryComp (formulaRename liftIndex) (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))).eqTrans (Rename.launch _ _ _)

def liftAt (a x : Term n) : Proof Δ (.eq (act liftIndex (Rename.key a .zero) a x) (.unary .succ x)) := by
  let xs : Fin 2 → Term n := Fin.cases x (Fin.cases .zero Fin.elim0)
  exact (startAction _ _ _ _).eqTrans (unaryComp .succ (.proj 0) xs (.equation (.proj 0 xs)))

def substAt (a x : Term n) : Proof Δ (.eq (act instantiateIndex (Rename.key a x) a .zero) x) :=
  (startAction _ _ _ _).eqTrans ((Inst.indexEq .zero x).eqTrans (zeroBranch _ _))

def liftedNum (i : Term n) : Proof Δ (.eq (.unary formulaLift (num i)) (result i .one)) :=
  (liftStart _).eqTrans (action (initial _ _) (liftAt _ _))

def numeralsAgree (room : Room Δ (num i) r k)
    (e : Proof Δ (.eq (act f k r .zero) .one)) :
    Proof Δ (.eq (Rename.entry f (num i) r k) (.unary formulaLift (num i))) :=
  (action room e).eqTrans (liftedNum _).symmEq

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
