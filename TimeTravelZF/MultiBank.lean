import TimeTravelZF.MultiPlans

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def firstBank (N s g : Term n) := Birth.output N s (index s g) (.numeral 3)
def bankBase (s : Term n) := plus (Birth.count s) (.numeral 4)
def bankBoard (N s g : Term n) := Birth.output N (firstBank N s g) (bankBase s) .one

def bankBound (N s g : Term n) :
    let pre := Birth.loop N (Birth.mid N s (index s g) (.numeral 3)) (.numeral 2)
    Proof Δ (Internal.lower (Birth.count pre) (.unary .succ (bankBase s))) := by
  let x := index s g
  have a := (Birth.growIns.widthEq (Δ := Δ) (.numeral 3)
    (Birth.beginIns N s x (.numeral 3))).eqTrans
      (mapTwo .add (mapOne Lists.size (Birth.prepareDots N s x (.numeral 3))) (.refl _))
  have b := Birth.growLoop.widthEq (Δ := Δ) (.numeral 2)
    (Birth.loopZero N (Birth.mid N s x (.numeral 3)))
  have len := b.eqTrans ((mapTwo .add a (.refl _)).eqTrans ((addAssoc _ _ _).eqTrans
    ((mapTwo .add (.refl _) (numeralSum 3 2)).eqTrans (addSucc _ (.numeral 4)))))
  exact replaceBound len.symmEq (.refl _) (withinSelf _)

def bankReady (N g : Term n) (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3))) :
    Birth.DrawReady Δ (firstBank N s g) (bankBase s) := by
  let x := index s g
  let pre := Birth.loop N (Birth.mid N s x (.numeral 3)) (.numeral 2)
  have e := Birth.loopNext (Δ := Δ) N (Birth.mid N s x (.numeral 3)) (.numeral 2)
  have ds := mapOne .leftCode (mapOne .rightCode e)
  have down := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))
  have bound := bankBound (Δ := Δ) N s g
  have ce := liveEq (mapThree ceilings ds.symmEq down.symmEq (.refl (bankBase s)))
    (Birth.roofCeiling N bound)
  have len := (mapOne Lists.size ds).eqTrans (Birth.countNext N pre .zero)
  have ok := replaceBound len.symmEq (.refl _) (withinNext bound)
  have ctl := Birth.decrement N x (.numeral 3) (Birth.notLast (withinPrev room))
  have amount := replaceBound ((mapOne .leftCode ctl).eqTrans (pairFields.left _ _)).symmEq
    (.refl _) (Birth.predLower room)
  exact ⟨ok,ce,positiveOf (withinPrev amount),
    .impIntro (.absurd (.impElim (PRA.under _ (Birth.notLast amount)) assumeEq))⟩

def bankMoves (s g : Term n) :=
  push (Birth.action (bankBase s) .one) (push (Birth.action (index s g) (.numeral 3)) g)

def playBank (old : Proof Δ (valid N g s))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3))) :
    Played Δ N g s (bankTape (index s g) (Birth.count s)) (bankMoves s g) (bankBoard N s g) := by
  have start := Anchor.ready (Proof.conjRight old) (withinPrev room)
  have first := (empty old).draw start (Proof.succNotZero (.numeral 2))
  exact first.draw (bankReady N g room) (.succNotZero .zero)

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
