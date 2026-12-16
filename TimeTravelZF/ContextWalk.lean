import TimeTravelZF.TreeClash

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

def after (g i : Term n) := Term.binary (walk headP) i g

def fitOfGap {x y d : Term n} (e : Proof Δ (.eq (.binary .add y d) x)) :
    Proof Δ (Internal.lower x y) :=
  (mapTwo .add (.refl y) ((mapTwo .sub e.symmEq (.refl y)).eqTrans (cancelFirst y d))).eqTrans e

def endFit {y : Term n} (e : Proof Δ (Internal.lower .zero y)) : Proof Δ (.eq y .zero) :=
  (cancelAdd y _).symmEq.eqTrans ((mapTwo .sub e (.refl _)).eqTrans (zeroSub _))

def startFit (g : Term n) : Proof Δ (Internal.lower (.binary .sub g .zero) (after g .zero)) :=
  fitOfGap (d := .zero) ((addZero _).eqTrans ((walkZero headP g).eqTrans (subZero g).symmEq))

/-- While the current list is live, one step of the walk consumes at least
one unit of the original code. This is independent of its element codes. -/
def nextFit (g i : Term n) (live : Proof Δ (nonzeroTerm (after g i)))
    (h : Proof Δ (Internal.lower (.binary .sub g i) (after g i))) :
    Proof Δ (Internal.lower (.binary .sub g (.unary .succ i)) (after g (.unary .succ i))) := by
  let w := after g i
  let d := Term.binary .sub (.binary .sub g i) w
  let u := hd w
  let v := tl w
  let z := rightGap u v
  have gapEq := (PairRange.nonempty live).symmEq.eqTrans ((nodeRightGap u v).eqTrans
    ((addComm z _).eqTrans (succAdd v z)))
  have rem := (mapTwo .add gapEq (.refl d)).eqTrans
    ((succAdd _ d).eqTrans (mapOne .succ (addAssoc v z d)))
  have small := (subSucc g i).eqTrans ((mapOne .pred (h.symmEq.eqTrans rem)).eqTrans
    (predSucc _))
  have step := (walkSucc headP i g (Δ := Δ)).eqTrans
    (unaryComp .rightCode .pred (Fin.cases w Fin.elim0) (.refl _))
  exact fitOfGap ((mapTwo .add step (.refl (.binary .add z d))).eqTrans small.symmEq)

def finalZero (g : Term n) (fit : Proof Δ (Internal.lower (.binary .sub g g) (after g g))) :
    Proof Δ (.eq (after g g) .zero) :=
  endFit ((mapTwo .add (.refl _) (mapTwo .sub (diffSelf g).symmEq (.refl _))).eqTrans
    (fit.eqTrans (diffSelf g)))

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
