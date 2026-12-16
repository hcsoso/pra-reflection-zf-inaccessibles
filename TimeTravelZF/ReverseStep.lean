import TimeTravelZF.ReversePass

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script
open ZF.ScriptStack

def gapNext {a b : Term n} (h : Proof Δ (lower a (.unary .succ b))) :
    Proof Δ (.eq (.binary .sub a b) (.unary .succ (.binary .sub a (.unary .succ b)))) := by
  let d := Term.binary .sub a (.unary .succ b)
  have e := (addSucc b d).eqTrans ((succAdd b d).symmEq.eqTrans h)
  exact (mapTwo .sub e.symmEq (.refl b)).eqTrans (cancelFirst _ _)

def indexCongr {a b c : Term n} (e : Proof Δ (.eq a b)) (h : Proof Δ (lower c a)) :
    Proof Δ (lower c b) := withinOf ((mapTwo .add e.symmEq (.refl _)).eqTrans h)

variable (g : Program 2)

def rewindCongr (total : Term n) {a b : Term n} (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (rewind g total a) (rewind g total b)) :=
  mapTwo (pass g) (mapTwo .sub (.refl _) (mapOne Lists.size e)) (.refl _)

def valuesCongr (total : Term n) {a b : Term n} (e : Proof Δ (.eq a b)) :
    Proof Δ (.eq (values g total a) (values g total b)) :=
  mapOne .rightCode (rewindCongr g total e)

def alignedCongr {total a b : Term n} (e : Proof Δ (.eq a b))
    (h : Proof Δ (aligned g total a)) : Proof Δ (aligned g total b) :=
  .conjIntro (indexCongr (mapOne Lists.size e) (.conjLeft h))
    ((rewindCongr g total e.symmEq).eqTrans ((Proof.conjRight h).eqTrans
      (mapTwo .pairCode e (valuesCongr g total e))))

def rewindPop {total l x : Term n} (h : Proof Δ (aligned g total (.binary .nodeCode x l))) :
    Proof Δ (.eq (rewind g total l) (.binary .pairCode l
      (.binary g x (values g total (.binary .nodeCode x l))))) := by
  have le := indexCongr (sizeCons x l) (Proof.conjLeft h)
  have d := (gapNext le).eqTrans (mapOne .succ
    (mapTwo .sub (.refl _) (sizeCons x l).symmEq))
  exact (mapTwo (pass g) d (.refl _)).eqTrans ((passNext g _ _).eqTrans
    ((mapOne (consume g) (.conjRight h)).eqTrans (consumeFrame g _ _ _)))

def alignedPop {total l x : Term n} (h : Proof Δ (aligned g total (.binary .nodeCode x l))) :
    Proof Δ (aligned g total l) := by
  have e := rewindPop g h
  have v := (mapOne .rightCode e).eqTrans (pairFields.right _ _)
  exact .conjIntro (withinPrev (indexCongr (sizeCons x l) (.conjLeft h)))
    (e.eqTrans (mapTwo .pairCode (.refl _) v.symmEq))

variable (f : Program 2)

def alignedBefore (total j s : Term n)
    (h : Proof Δ (aligned g total (savedLog f (.unary .succ j) s))) :
    Proof Δ (aligned g total (savedLog f j s)) := by
  let P := Formula.eq (cellAt (stackAt f j s)) .zero
  have split : Proof Δ (.imp P.neg P.neg) := .impIntro (.logical (.premise .zero))
  refine casesOf (P := P) (Q := P.neg) split ?_ ?_
  · have e := Proof.conjRight (noVisit (Δ := P :: Δ) f j s assumeEq)
    exact alignedCongr g e (PRA.under _ h)
  · have e := Proof.conjRight (visit (Δ := P.neg :: Δ) f j s (.logical (.premise .zero)))
    exact alignedPop g (alignedCongr g e (PRA.under _ h))

def beforeBound {p i : Term n} (h : Proof Δ (lower p (.unary .succ i))) :
    Proof Δ (lower p (.unary .succ (.binary .sub p (.unary .succ i)))) :=
  withinOf ((succAdd _ i).eqTrans ((mapOne .succ (addComm _ i)).eqTrans
    ((succAdd i _).symmEq.eqTrans h)))

def backLaw (p s i : Term n) :=
  Formula.imp (lower p i) (aligned g (savedLog f p s) (savedLog f (.binary .sub p i) s))

def backZero (p s : Term n) : Proof Δ (backLaw g f p s .zero) :=
  .impIntro (alignedCongr g (mapOne .rightCode (mapTwo (logRun (scriptStep f))
    (subZero p).symmEq (.refl s))) (alignedStart g _))

def backNext (p s i : Term n) :
    Proof Δ (.imp (backLaw g f p s i) (backLaw g f p s (.unary .succ i))) := by
  refine .impIntro (.impIntro ?_)
  let Γ := lower p (.unary .succ i) :: backLaw g f p s i :: Δ
  have le : Proof Γ (lower p (.unary .succ i)) := .logical (.premise .zero)
  have ih : Proof Γ (backLaw g f p s i) := .logical (.premise (.succ .zero))
  have e := mapOne .rightCode (mapTwo (logRun (scriptStep f)) (gapNext le) (.refl s))
  exact alignedBefore g f _ _ _ (alignedCongr g e (.impElim ih (withinPrev le)))

end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
