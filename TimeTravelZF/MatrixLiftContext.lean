import TimeTravelZF.MatrixLogicalSteps

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Compare
open Script.Scan Lowering Single ZF.Bisimulation

variable {q : Program 3} {x y a b g d l r : Term n}

def up (a : Term n) := Term.unary formulaLift a
def raised (x y a b : Term n) := triple (.unary .succ x) (.unary .succ y) (up a) (up b)

def zeroDepth (a : Term n) : Proof Δ (.eq (Rename.depth (Rename.key a .zero) a) .zero) :=
  (mapTwo .sub (pairFields.left _ _) (.refl _)).eqTrans (diffSelf _)

def liftSlot (a x : Term n) :
    Proof Δ (.eq (Rename.act liftIndex (Rename.key a .zero) a x) (.unary .succ x)) :=
  Rename.shiftFree _ (replaceBound (.refl _) (zeroDepth a).symmEq (fitOfGap (zeroAdd x)))

def liftSame (x y : Term n) :
    Proof Δ (.eq (.unary Commute.targetLift (same x y)) (same (.unary .succ x) (.unary .succ y))) := by
  let a := joinCode 0 x y
  let d := Term.unary .succ (larger x y)
  have sc : Proof Δ (fitsAt d a) :=
    liveEq (scopeOpen d a _ (atomArity 0 (by decide) x y)).symmEq
      (scopedBy (.succNotZero _) (withinSelf _))
  have e := (Rename.liftLaunch (Δ := Δ) a).eqTrans
    ((Rename.atAtom liftIndex 0 (by decide) x y a (Rename.key a .zero)).eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (liftSlot a x) (liftSlot a y))))
  exact (Commute.liftFormula sc).symmEq.eqTrans (mapOne (Source.render templates) e)

def liftDenial (sc : Proof Δ (fitsAt d a)) :
    Proof Δ (.eq (.unary Commute.targetLift (tagTerm 8 (rendered a)))
      (tagTerm 8 (rendered (up a)))) := by
  let t := tagTerm 8 (rendered a)
  let w := Rename.key t .zero
  let xs : Fin 1 → Term n := Fin.cases t Fin.elim0
  have sync : Rename.Sync Δ a a (Rename.key a .zero) t w :=
    ⟨Rename.initial _ _,(Rename.initial t .zero).below (bodySmaller _ _),
      (zeroDepth a).eqTrans (zeroDepth t).symmEq,
      (pairFields.right _ _).eqTrans (pairFields.right _ _).symmEq⟩
  have h := (mapOne (Source.render templates) (Rename.liftLaunch a)).eqTrans
    (Commute.uniform liftIndex sync sc)
  have launch := binaryComp (Δ := Δ) (Commute.targetRename liftIndex) (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))
  exact launch.eqTrans ((Commute.launch liftIndex t .zero).eqTrans
    ((Rename.Target.atNeg liftIndex (rendered a) t w (withinSelf _)).eqTrans
      (mapTwo .nodeCode (.refl _) h.symmEq)))

def liftTriple (x y : Term n) (ha : Proof Δ (fitsAt d a)) (hb : Proof Δ (fitsAt d b)) :
    Proof Δ (.eq (imageOf Commute.targetLift (triple x y a b)) (raised x y a b)) := by
  have last := (Close.imageOne (Δ := Δ) (tagTerm 8 (rendered b))).eqTrans
    (mapTwo .nodeCode (liftDenial hb) (.refl _))
  have mid := (imageCons Commute.targetLift (rendered a) (Single.one (tagTerm 8 (rendered b)))).eqTrans
    (mapTwo .nodeCode (Commute.liftFormula ha).symmEq last)
  exact (imageCons Commute.targetLift (same x y) _).eqTrans (mapTwo .nodeCode (liftSame x y) mid)

end TreeScan.Compare
end TimeTravelZF.Aux.Replay.Numeric.Internal
