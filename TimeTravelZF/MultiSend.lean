import TimeTravelZF.MultiSteps

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def sendObj (x b k : Term n) : Proof Δ (.eq (.binary sendCode (tagTerm 3 (pair x b)) k)
    (tagTerm 3 (pair (plus k x) (.binary sendCode b k)))) := by
  let addr := tagTerm 3 (pair x b)
  let ys := input addr (.binary (paramTable Env.sendStep) addr k) k
  have e : Proof Δ (.eq (.app (.proj 0) ys) addr) := .equation (.proj 0 ys)
  have shift : Proof Δ (.eq (.app (.proj 2) ys) k) := .equation (.proj 2 ys)
  have tag := (firstEq e).eqTrans (headEq _ _)
  have body := (moreEq e).eqTrans (tailEq _ _)
  have right := (ternaryComp .readTable _ (.proj 1) _ ys e (.equation (.proj 1 ys))
    (secondField body)).eqTrans (paramRead Env.sendStep k (rightSmaller (.numeral 3) x b))
  have arg := binaryComp .pairCode _ _ ys (binaryComp .add _ _ ys shift (firstField body)) right
  refine (courseEquation Env.sendStep addr k).eqTrans ?_
  unfold Env.sendStep
  exact binaryComp .nodeCode _ _ ys tag (skipLt 1 2 _ tag (skipLt 2 1 _ tag
    (skipLt 3 0 _ tag (takeLt 3 _ tag arg))))

def sendRow (x k : Term n) :
    Proof Δ (.eq (.binary sendCode (tagTerm 1 x) k) (tagTerm 1 (shift x k))) := by
  let addr := tagTerm 1 x
  let ys := input addr (.binary (paramTable Env.sendStep) addr k) k
  have e : Proof Δ (.eq (.app (.proj 0) ys) addr) := .equation (.proj 0 ys)
  have tag := (firstEq e).eqTrans (headEq _ _)
  have body := (moreEq e).eqTrans (tailEq _ _)
  refine (courseEquation Env.sendStep addr k).eqTrans ?_
  unfold Env.sendStep
  exact binaryComp .nodeCode _ _ ys tag (skipLt 1 0 _ tag (takeLt 1 _ tag
    (binaryComp shiftSlots _ (.proj 2) ys body (.equation (.proj 2 ys)))))

def triple (a b c : Term n) := push a (push b (push c .zero))
def row (a b c : Term n) := tagTerm 1 (triple a b c)
def bankValue (m k : Term n) := row (plus k (plus m (.numeral 3))) (plus k (plus m (.numeral 4)))
  (plus k (plus m (.numeral 6)))

def sendBank (m k : Term n) :
    Proof Δ (.eq (.binary sendCode (bankArg m) k)
      (tagTerm 3 (pair (plus k (plus m (.numeral 6))) (bankValue m k)))) := by
  let a := plus m (.numeral 3)
  let b := plus m (.numeral 4)
  let c := plus m (.numeral 6)
  have last := (shiftCons (Δ := Δ) c .zero k).eqTrans
    (mapTwo .nodeCode (.refl _) (shiftNil _))
  have mid := (shiftCons b (push c .zero) k).eqTrans (mapTwo .nodeCode (.refl _) last)
  have first := (shiftCons a (push b (push c .zero)) k).eqTrans (mapTwo .nodeCode (.refl _) mid)
  have shifted := (sendRow (triple a b c) k).eqTrans (mapTwo .nodeCode (.refl _) first)
  exact (sendObj c (row a b c) k).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode (.refl _) shifted))

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
