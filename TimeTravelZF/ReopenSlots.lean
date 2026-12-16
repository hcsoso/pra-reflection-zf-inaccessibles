import TimeTravelZF.MatrixLiftContext

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Reopen
open Script.Scan ZF.Bisimulation Rename
open Commute (request args fields Fields remS remT envS envT delta deltaP deltaEq
  addZeros splitZeros deltaIntro deltaElim boundZero)

variable {a b r k t w d x y : Term n}

def slot (x h v : Term n) :=
  Term.ternary (underBinders instantiateIndex)
    (.ternary (underBinders liftIndex) x (.unary .succ h) v) h .zero

def fixed (h v : Term n) : Proof Δ (.eq (slot h h v) h) := by
  have lt := toUpper (Δ := Δ) (withinSelf (.unary .succ h))
  have z := (mapTwo instantiateIndex (diffSelf (Δ := Δ) h) (.refl .zero)).eqTrans
    ((Inst.indexEq .zero .zero).eqTrans (zeroBranch _ _))
  exact (mapThree (underBinders instantiateIndex) (fixedSlot liftIndex v lt) (.refl h) (.refl .zero)).eqTrans
    ((freeSlot instantiateIndex .zero (withinSelf h)).eqTrans
      ((mapTwo .add (.refl _) z).eqTrans (addZero _)))

def above (v : Term n) (lt : Proof Δ (Internal.lower x (.unary .succ y))) :
    Proof Δ (.eq (slot x y v) x) := by
  let z := Term.binary .sub x y
  have le := withinPrev lt
  have e := (addSucc y z).eqTrans (mapOne .succ le)
  have gap := (mapTwo .sub e.symmEq (.refl y)).eqTrans (cancelFirst _ _)
  have inst := (mapTwo instantiateIndex gap (.refl .zero)).eqTrans
    ((Inst.indexEq _ _).eqTrans ((succBranch _ _ _).eqTrans (predSucc _)))
  exact (mapThree (underBinders instantiateIndex) (shiftFree v lt) (.refl y) (.refl .zero)).eqTrans
    ((freeSlot instantiateIndex .zero (fitOfGap e)).eqTrans
      ((mapTwo .add (.refl y) inst).eqTrans le))

def cancelSlot (x y v : Term n) : Proof Δ (.eq (slot x y v) x) := by
  refine casesOf (P := Internal.lower x y) (Q := upper x y) (Internal.compare x y) ?_ ?_
  · let Γ := Internal.lower x y :: Δ
    have h : Proof Γ (Internal.lower x y) := assumeEq
    refine casesOf (P := Internal.lower y x) (Q := upper y x) (Internal.compare y x) ?_ ?_
    · have e := PairRange.antisymm (PRA.under (Internal.lower y x) h) assumeEq
      exact (mapThree (underBinders instantiateIndex)
        (mapThree (underBinders liftIndex) e (.refl _) (.refl v)) (.refl y) (.refl .zero)).eqTrans
        ((fixed y v).eqTrans e.symmEq)
    · exact above v (PairRange.strictBound assumeEq)
  · have lt : Proof (upper x y :: Δ) (upper x y) := assumeEq
    have more := toUpper (withinPrev (incBound (PairRange.strictBound lt)))
    exact (mapThree (underBinders instantiateIndex) (fixedSlot liftIndex v more)
      (.refl y) (.refl .zero)).eqTrans (fixedSlot instantiateIndex .zero lt)

def liftedBody (a r k : Term n) := Rename.entry liftIndex a r k
def restored (a r k t w : Term n) := Rename.entry instantiateIndex (liftedBody a r k) t w
def restores (a r k t w : Term n) := Formula.eq (restored a r k t w) a

structure Offset (Δ : List (Formula n)) (a r k t w : Term n) where
  src : Room Δ a r k
  dst : Room Δ (liftedBody a r k) t w
  level : Proof Δ (.eq (depth k r) (.unary .succ (depth w t)))
  data : Proof Δ (.eq (.unary .rightCode w) .zero)

end TreeScan.Reopen
end TimeTravelZF.Aux.Replay.Numeric.Internal
