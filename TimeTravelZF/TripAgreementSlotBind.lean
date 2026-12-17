import TimeTravelZF.TripAgreementSlotRead

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ObjectWalk
open Occurrence Inputs
namespace SlotMap
variable {op : Program 2}

def change (ex : Proof Δ (.eq x u)) (ey : Proof Δ (.eq y v))
    (ok : Proof Δ (reads op m d b x y)) : Proof Δ (reads op m d b u v) :=
  (mapTwo (Inputs.check (test op)) (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode ex.symmEq ey.symmEq))).eqTrans ok

def head (op : Program 2) (a x y d b : Term n) :
    Proof Δ (.eq (Env.get (push a x) .zero)
      (Env.get (push a y) (renameAt op (.unary .succ d) b .zero))) :=
  (Env.first _ _).eqTrans ((Env.first _ _).symmEq.eqTrans
    (mapTwo getDefault (.refl _) (Rename.boundZero _ _ _).symmEq))

def tail (a : Term n) (ok : Proof Δ (reads op m d b x y)) (le : Proof Δ (Internal.lower m i)) :
    Proof Δ (.eq (Env.get (push a x) (.unary .succ i))
      (Env.get (push a y) (renameAt op (.unary .succ d) b (.unary .succ i)))) :=
  (Env.next _ _ _).eqTrans ((lookup ok le).eqTrans ((Env.next _ _ _).symmEq.eqTrans
    (mapTwo getDefault (.refl _) (Rename.underSucc _ _ _ _).symmEq)))

def bind (a : Term n) (ok : Proof Δ (reads op m d b x y)) :
    Proof Δ (reads op m (.unary .succ d) b (push a x) (push a y)) := by
  apply build
  intro P j le
  refine casesOf (P := .eq j .zero) (Q := .eq j (.unary .succ (.unary .pred j)))
    (zeroCases j) ?_ ?_
  · have h : Proof (.eq j .zero :: P :: Δ) (.eq j .zero) := assumeEq
    exact (mapTwo getDefault (.refl _) h).eqTrans ((head op a x y d b).eqTrans
      (mapTwo getDefault (.refl _) (mapThree (underBinders op) h.symmEq (.refl _) (.refl _))))
  · let Q := Formula.eq j (.unary .succ (.unary .pred j))
    have h : Proof (Q :: P :: Δ) Q := assumeEq
    have lt := withinPrev (replaceBound (.refl _) h (PRA.under Q le))
    exact (mapTwo getDefault (.refl _) h).eqTrans
      ((tail a (PRA.under Q (PRA.under P ok)) lt).eqTrans
        (mapTwo getDefault (.refl _) (mapThree (underBinders op) h.symmEq (.refl _) (.refl _))))

open Joint (mask maskPush)

/-- Record presence separately. In particular, a zero handle and a
missing slot both read as zero in the ordinary environment. -/
def aligned (op : Program 2) (m d b x y : Term n) :=
  Formula.conj (reads op m d b x y) (reads op m d b (mask x) (mask y))

def lifting (m b x a : Term n) :
    Proof Δ (aligned liftIndex m .zero b x (push a x)) :=
  .conjIntro (lift m b x a) (change (.refl _) (maskPush _ _).symmEq (lift m b (mask x) .one))

def opening (m : Term n) (live : Proof Δ (inRange y b)) :
    Proof Δ (aligned instantiateIndex m .zero b (push (Env.get y b) y) y) :=
  .conjIntro (instanceAt m b y)
    (change ((mapTwo .nodeCode (Joint.marked live) (.refl _)).eqTrans (maskPush _ _).symmEq)
      (.refl _) (instanceAt m b (mask y)))

def object (a : Term n) (ok : Proof Δ (aligned op m d b x y)) :
    Proof Δ (aligned op m (.unary .succ d) b (push a x) (push a y)) :=
  .conjIntro (bind a (.conjLeft ok))
    (change (maskPush _ _).symmEq (maskPush _ _).symmEq (bind .one (.conjRight ok)))

end SlotMap
end ObjectWalk

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
