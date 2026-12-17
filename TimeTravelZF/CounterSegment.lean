import TimeTravelZF.CounterLength
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

variable {b g q r u v : Term n}

/-- A single quantifier-free assertion, suitable for induction with
computed contexts and continuations. -/
def segment (p d g b t : Term n) : Formula n :=
  .conj (Internal.lower p t)
    (.eq (.binary (scriptRun rules) t (.unary .succ (stack p d g b))) (.unary .succ b))

theorem segmentQF (p d g b t : Term n) : QuantifierFree (segment p d g b t) :=
  .conj (.eq _ _) (.eq _ _)

def fork (step : Proof Δ (.eq (.unary (scriptStep rules) (.unary .succ (stack p d g b)))
      (.unary .succ (stack l d x (stack r d y b)))))
    (bound : Proof Δ (Internal.lower p (.unary .succ (.binary .add u v))))
    (left : Proof Δ (segment l d x (stack r d y b) u))
    (right : Proof Δ (segment r d y b v)) :
    Proof Δ (segment p d g b (.unary .succ (.binary .add u v))) := by
  refine .conjIntro bound ?_
  exact (runFirst _ _ _).eqTrans ((mapTwo (scriptRun rules) (.refl _) step).eqTrans
    ((runAdd rules _ _ _).eqTrans ((mapTwo (scriptRun rules) (.refl v) (.conjRight left)).eqTrans
      (.conjRight right))))

def cut (scope : Proof Δ (nonzeroTerm (.binary scopedZF d a)))
    (left : Proof Δ (segment l d (push a g) (stack r d (push (negCode a) g) b) u))
    (right : Proof Δ (segment r d (push (negCode a) g) b v)) :
    Proof Δ (segment (join a l r) d g b (.unary .succ (.binary .add u v))) := by
  have h := addBudget u (Proof.conjLeft right)
  have rev := replaceBound (addComm _ _) (addComm _ _) h
  exact fork (cutAt _ _ _ _ scope)
    (extendBound (joinBudget a r (.conjLeft left)) (incBound rev)) left right

def leaf (step : Proof Δ (.eq (.unary (scriptStep rules) (.unary .succ (stack p d g b)))
      (.unary .succ b))) (pos : Proof Δ (nonzeroTerm p)) :
    Proof Δ (segment p d g b .one) :=
  .conjIntro (atLeastOne pos) ((runFirst rules _ _).eqTrans ((runZero _ _).eqTrans step))

def clashValue (k p d g t : Term n) (valid : Proof Δ (nonzeroTerm (.unary ArityProgram.setArity p)))
    (both : Proof Δ (sourcePremises p g)) :
    Proof Δ (.eq (.binary (checkerBranches 0) (atFrame k p d g) t) (.unary .succ t)) := by
  let xs : Fin 2 → Term n := Fin.cases (atFrame k p d g) (Fin.cases t Fin.elim0)
  have a := paramEq (Δ := Δ) k p d g t
  have c := gammaEq (Δ := Δ) k p d g t
  have ar := unaryComp ArityProgram.setArity Source.param xs a
  have pos := binaryComp .contextMember Source.gammaP Source.param xs c a
  have neg := binaryComp .contextMember Source.gammaP _ xs c (fixedEq 2 a)
  have tail := unaryComp .succ (.proj 1) xs (Δ := Δ) (.equation (.proj 1 xs))
  have body := guardValue pos (guardValue neg tail)
  have value := ternaryComp .ifZero _ (.zero 2) _ xs ar (.equation (.zero xs)) body
  exact value.eqTrans ((passLive valid).eqTrans
    ((guardPass _ (.conjLeft both)).eqTrans (guardPass _ (.conjRight both))))

def clash (d b : Term n) (valid : Proof Δ (nonzeroTerm (.unary ArityProgram.setArity a)))
    (yes : Proof Δ (present g a)) (no : Proof Δ (present g (negCode a))) :
    Proof Δ (segment (push .zero a) d g b .one) :=
  leaf ((startRule (j := 0) (by decide) a d g b).eqTrans
    (clashValue _ _ _ _ _ valid (.conjIntro yes no))) (nodeLive _ _)

def immediate (g b : Term n) (scope : Proof Δ (nonzeroTerm (.binary scopedZF d a))) :
    Proof Δ (segment (push .zero a) d (push a (push (negCode a) g)) b .one) :=
  clash d b (.conjLeft (scopePass scope)) (presentHead _ _) (presentTail _ (presentHead _ _))

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
