import TimeTravelZF.TotalLookup

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Env
open Script.Scan
variable {x y i t d : Term n}

/-- An upper bound on all coordinates can be tested without a bound
on the indices which later instructions will ask for. -/
def peakStep : Program 3 :=
  let c : Program 3 := .proj 0
  let a := tailP.apply₁ c
  let b := readTable.apply₃ c (.proj 1) (headP.apply₁ c)
  ifZero.apply₃ c (.zero 3) (ifZero.apply₃ (sub.apply₂ b a) a b)

def peak (t : Term n) := Term.binary (paramCourse peakStep) t .zero
def live (d t : Term n) := Internal.lower d (.unary .succ (peak t))

def peakMap (e : Proof Δ (.eq x y)) : Proof Δ (.eq (peak x) (peak y)) :=
  mapTwo _ e (.refl _)

def peakNil : Proof Δ (.eq (peak .zero) .zero) := by
  let xs := input .zero (.binary (paramTable peakStep) .zero .zero) (.zero : Term n)
  refine (courseEquation peakStep .zero .zero).eqTrans ?_
  unfold peakStep
  exact takeZero (.proj 0) (.zero 3) _ xs (.equation (.proj 0 xs)) (.equation (.zero xs))

def peakCons (h g : Term n) :
    Proof Δ (.eq (peak (push h g)) (larger h (peak g))) := by
  let x := push h g
  let xs := input x (.binary (paramTable peakStep) x .zero) .zero
  have c : Proof Δ (.eq (.app (.proj 0) xs) x) := .equation (.proj 0 xs)
  have a := (unaryComp tailP _ xs c).eqTrans (pairFields.tailNode h g)
  have rest := (unaryComp headP _ xs c).eqTrans (pairFields.headNode h g)
  have b := (ternaryComp .readTable _ (.proj 1) _ xs c (.equation (.proj 1 xs)) rest).eqTrans
    (readTail peakStep h g .zero)
  refine (courseEquation peakStep x .zero).eqTrans ?_
  unfold peakStep
  exact takeSucc (.proj 0) (.zero 3) _ xs (c.eqTrans (nodeEq _ _))
    (ternaryComp .ifZero _ _ _ xs (binaryComp .sub _ _ xs b a) a b)

def headBound (x t : Term n) : Proof Δ (Internal.lower (peak (push x t)) x) :=
  replaceBound (peakCons x t).symmEq (.refl _) (.conjLeft (maxBounds x (peak t)))

def tailBound (x t : Term n) : Proof Δ (Internal.lower (peak (push x t)) (peak t)) :=
  replaceBound (peakCons x t).symmEq (.refl _) (.conjRight (maxBounds x (peak t)))

def emptyLive (h : Proof Δ (Internal.lower d .one)) : Proof Δ (live d .zero) :=
  replaceBound (.refl _) (mapOne .succ peakNil.symmEq) h

def extend (h : Proof Δ (Internal.lower d (.unary .succ x))) (ok : Proof Δ (live d t)) :
    Proof Δ (live d (push x t)) := by
  have pos := Proof.impElim (zeroCases d) (liveEq (subZero _)
    (shrinkBound (fitOfGap (zeroAdd x)) (diffLive h)))
  have a := withinFromSub ((subBoth x (.unary .pred d)).symmEq.eqTrans
    ((mapTwo .sub (.refl _) pos.symmEq).eqTrans
      ((mapTwo .sub (.refl _) h.symmEq).eqTrans (subBound _ _))))
  have b := withinFromSub ((subBoth (peak t) (.unary .pred d)).symmEq.eqTrans
    ((mapTwo .sub (.refl _) pos.symmEq).eqTrans
      ((mapTwo .sub (.refl _) ok.symmEq).eqTrans (subBound _ _))))
  exact replaceBound pos.symmEq (mapOne .succ (peakCons _ _).symmEq) (incBound (capMax a b))

end TreeScan.Env

end TimeTravelZF.Aux.Replay.Numeric.Internal
