import TimeTravelZF.AnchorSeed

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Anchor
open Script.Scan Grid Birth
variable {s N g h x y t a b c d i j r u v z k m : Term n}

def packed (g s c : Term n) := pair g (pair (.unary .succ s) c)
def valid (N g s : Term n) :=
  Formula.conj (.eq (.ternary Batch.runBlock N (.unary .succ (initial N)) g) (.unary .succ s))
    (track s g)

def beginRun (N : Term n) : Proof Δ (valid N .zero (initial N)) :=
  .conjIntro (runNil _ _) (seedTrack N)

def nextDraw (ok : Proof Δ (valid N g s)) (legal : DrawReady Δ s x)
    (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (valid N (push (action x k) g) (output N s x k)) :=
  .conjIntro (appendDraw (.conjLeft ok) legal pos) (draw N x k (.conjRight ok))

def nextTrip {w : Term n} (ok : Proof Δ (valid N g s))
    (h : Guards Δ N s x z y t j a b c d u v w) :
    Proof Δ (valid N (push (Travel.move x z y t j) g) (result s a d u v j z)) :=
  .conjIntro ((runCons _ _ _ _).eqTrans
    ((mapThree tick (.refl _) (.conjLeft ok) (.refl _)).eqTrans
      ((tickEq _ _ _ _ _ _ _).eqTrans (Travel.execute h))))
    (trip _ _ _ _ _ _ _ _ _ (.conjRight ok))

def updateSingle (N g s c a b : Term n)
    (exec : Proof Δ (.eq (.ternary tick N (.unary .succ s) a) (.unary .succ t))) :
    Proof Δ (.eq (.ternary Numeric.update N (packed g s c) (pair (push a .zero) b))
      (packed (push a g) t b)) := by
  let ys := input N (packed g s c) (pair (push a .zero) b)
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have st : Proof Δ (.eq (.app (.proj 1) ys) (packed g s c)) := .equation (.proj 1 ys)
  have cmd : Proof Δ (.eq (.app (.proj 2) ys) (pair (push a .zero) b)) := .equation (.proj 2 ys)
  have past := firstField st
  have board := firstField (secondField st)
  have batch := firstField cmd
  have store := (binaryComp Batch.extend _ _ ys past batch).eqTrans ((extendCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (extendNil _)))
  have play := (ternaryComp Batch.runBlock _ _ _ ys hn board batch).eqTrans
    ((runCons _ _ _ _).eqTrans ((mapThree tick (.refl _) (runNil _ _) (.refl _)).eqTrans exec))
  exact binaryComp .pairCode _ _ ys store (binaryComp .pairCode _ _ ys play (secondField cmd))

def advanceSingle {emit : Program 3} (p : Term n)
    (cmd : Proof Δ (.eq (.ternary emit N p (packed g s c)) (pair (push a .zero) b)))
    (exec : Proof Δ (.eq (.ternary tick N (.unary .succ s) a) (.unary .succ t))) :
    Proof Δ (.eq (.ternary (Numeric.advance emit) N p (packed g s c))
      (packed (push a g) t b)) := by
  let ys := input N p (packed g s c)
  exact (ternaryComp Numeric.update (.proj 0) (.proj 2) emit ys (.equation (.proj 0 ys))
    (.equation (.proj 2 ys)) cmd).eqTrans (updateSingle _ _ _ _ _ _ exec)

end TreeScan.Travel.Anchor

end TimeTravelZF.Aux.Replay.Numeric.Internal
