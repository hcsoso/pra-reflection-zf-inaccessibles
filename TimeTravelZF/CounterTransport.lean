import TimeTravelZF.CounterEnvironment
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Numerals
open Rename
variable {r k i j u v : Term n} {f : Program 2}


def slotMatch (f : Program 2) (r k x : Term n) :
    Matches Δ f r k 1 (slots x) (slots (act f k r x)) :=
  fun _ _ => .refl _

def mapBase (f : Program 2) (room : Room Δ (baseAt x) r k) :
    Proof Δ (.eq (Rename.entry f (baseAt x) r k) (baseAt (act f k r x))) :=
  (pureAction f).onTemplate _ (ZF.Omega.scoped_zero (by decide : 0 < 1)) room
    (slotMatch _ _ _ _)

def mapBlock (f : Program 2) (room : Room Δ (blockAt i x) r k) :
    Proof Δ (.eq (Rename.entry f (blockAt i x) r k) (blockAt i (act f k r x))) := by
  have sub := downRoom room
  have m := (slotMatch (Δ := Δ) f r k x).more (room.deeper (bodySmaller _ _))
  have e := (pureAction f).onTemplate _ (ZF.Omega.scoped_successor
    (by decide : 0 < 2) (by decide : 1 < 2)) (sub.below (rightSmaller _ _ _)) m
  have h := fixed (leftRoom room) (downZero f room)
  exact (atExists _ _ _ _ room.fits).eqTrans
    (mapTwo .nodeCode (.refl _) ((atJoin _ _ _ _ _ sub.fits).eqTrans (joinEq h e)))

def extra {A : Formula n} (room : Room Δ x r k) : Room (A :: Δ) x r k :=
  ⟨PRA.under _ room.fits,PRA.under _ room.cap⟩

/-- A variable numeral predicate behaves like a unary atom under
every renaming program, even below further quantifiers. -/
def mapResult (f : Program 2) (room : Room Δ (result i x) r k) :
    Proof Δ (.eq (Rename.entry f (result i x) r k) (result i (act f k r x))) := by
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · have e := onZero (Δ := Formula.eq i .zero :: Δ) (i := i) x assumeEq
    exact (entryEq f k e (.refl _)).eqTrans
      ((mapBase f ((extra room).change e)).eqTrans (onZero _ assumeEq).symmEq)
  · let P := Formula.eq i (.unary .succ (.unary .pred i))
    have e := onSucc (Δ := P :: Δ) (i := i) (j := .unary .pred i) x assumeEq
    exact (entryEq f k e (.refl _)).eqTrans
      ((mapBlock f ((extra room).change e)).eqTrans (onSucc _ assumeEq).symmEq)

def resultCongr (i : Term n) (e : Proof Δ (.eq x y)) : Proof Δ (.eq (result i x) (result i y)) := by
  let a := result (rise i) (.var 0)
  have inst (t : Term n) :
      (Formula.eq (rise (result i x)) a).instantiate t = Formula.eq (result i x) (result i t) := by
    simp only [a,result,block,sourceJoin,existsCode,num,joinCode,tagTerm,slots,Formula.instantiate,
      Formula.subst,Term.subst_ternary,Term.subst_unary,Term.subst_binary,substShape,substExt,
      dropRise,substLit,Term.subst,Fin.cases_zero]
    rfl
  rw [← inst y]
  refine Proof.replace _ e ?_
  rw [inst]
  exact .refl _

def instResult (i x : Term n) :
    Proof Δ (.eq (.binary formulaInstantiate (result i .zero) x) (result i x)) :=
  (Rename.launch _ _ _).eqTrans ((mapResult _ (initial _ _)).eqTrans
    (resultCongr i (substAt _ _)))

def resultFits (i : Term n) (fit : Proof Δ (Internal.lower d (.unary .succ x))) :
    Proof Δ (fitsAt d (result i x)) := by
  have old := liveEq (mapTwo scopedZF (.refl .one) (resultZero i)) (numFits (Δ := Δ) i)
  have broad := toValue old
  have cap := extendBound (incBound (atLeastOne (positiveOf
    (extendBound fit (incBound (fitOfGap (zeroAdd x))))))) (slotBound broad)
  have raised := liveEq (scopeOpen _ _ _ (.refl _)).symmEq (scopedBy (needLive broad) cap)
  exact liveEq (mapTwo scopedZF (.refl d) (instResult i x)) (Inst.scope (scopeMore raised) fit)

end Numerals

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
