import TimeTravelZF.BoundaryPositiveEdges
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

def ordinaryRoof (h : Proof Δ (.eq (.binary (Machine.ordinary k) b x)
    (.unary .succ (pair i (pair .one r))))) :
    Proof Δ (.eq (.binary (Machine.roof k) b x) .one) := by
  let ys : Fin 2 → Term n := Fin.cases b (Fin.cases x Fin.elim0)
  let test := Machine.ltP (.proj 1 : Program 2) (constNat 2 k)
  have raw := (unaryComp .pred (Machine.ordinary k) ys h).eqTrans (predSucc _)
  have flag := Target.left (Target.right raw)
  refine Orient.split (.eq (.app test ys) .one) ?_ ?_
  · exact Orient.selectYes assumeEq (numeralEquation ys 1)
  · exact Orient.selectNo (.logical (.premise .zero)) (PRA.under _ flag)

def raiseAt (k : Nat) (N p b j : Term n) :=
  afterBirth k N p b .zero (roofLabel k b j)

def between (k : Nat) (s x y j : Term n) :=
  Formula.conj (.eq (.binary (Machine.roof k) s y) .one)
    (.conj (mem (down s) (pair x y)) (mem (down s) (pair y j)))

/-- Slot j has level j+1. Asking for a roof of level j makes
the new roof strictly lower and still covers all inputs of level ≤ j. -/
def intermediate (N p : Term n) (hj : Proof Δ (slotBound k j))
    (hx : Proof Δ (Internal.lower (width k b) (.unary .succ x)))
    (low : Proof Δ (Internal.lower j (level k b x))) :
    Proof Δ (between k (raiseAt k N p b j) x (width k b) j) :=
  .conjIntro (ordinaryRoof (born _ _ _ _ _ _ _ _))
    (.conjIntro (roofAbove N p .zero hx low) (newBelow _ _ _ _ _ _ hj (withinSelf _)))

def chargedBody (d g m c r : Term n) := Target.body d g m (pair c r)
def request (k : Nat) (t j : Term n) := addMove k t .draw (cell (roof j) .zero)

def drawOne (prev : Proof Δ (.eq (resultAt k N t)
      (.unary .succ (Target.board p d g m (.unary .succ c) r))))
    (plan : Proof Δ (.eq (.binary (Machine.plan k) (chargedBody d g m c r) i) (.unary .succ u))) :
    let b := chargedBody d g m c r
    Proof Δ (.eq (resultAt k N (addMove k t .draw (cell i .zero)))
      (.unary .succ (pair (savedPage p b) (afterBirth k N p b .zero u)))) := by
  let b := chargedBody d g m c r
  have h := Target.start (Δ := Δ) (Machine.birthCode k) N (pair p b)
  exact advance .draw prev (finish (i := i) (a := .zero) (step h plan))

def roofResult (k : Nat) (N t p b x j : Term n) :=
  Formula.conj (.eq (.binary (game k).legal N (request k t j)) .one)
    (.conj (.eq (resultAt k N (request k t j))
      (.unary .succ (pair (savedPage p b) (raiseAt k N p b j))))
      (between k (raiseAt k N p b j) x (width k b) j))

def supply (prev : Proof Δ (.eq (resultAt k N t)
      (.unary .succ (Target.board p d g m (.unary .succ c) r))))
    (hj : Proof Δ (slotBound k j))
    (hx : Proof Δ (Internal.lower (width k (chargedBody d g m c r)) (.unary .succ x)))
    (low : Proof Δ (Internal.lower j (level k (chargedBody d g m c r) x))) :
    Proof Δ (roofResult k N t p (chargedBody d g m c r) x j) := by
  have h := drawOne prev (roofPlan _ (withinPrev hj))
  exact .conjIntro (legal h) (.conjIntro h (intermediate N p hj hx low))

def bothBelow (N : Term n) (hj : Proof Δ (slotBound k j)) :
    Proof Δ (.conj (mem (down (second k N .zero)) (pair (.numeral k) j))
      (mem (down (second k N .zero)) (pair (.numeral (k+1)) j))) :=
  .conjIntro (firstBelow N j hj (fitOfGap (zeroAdd _))) (secondBelow N j hj (fitOfGap (zeroAdd _)))

/-- Parameters in order of binding are budget, tape, archive, dots,
graph, marks, remaining counter, pointer, input and boundary. -/
def requestLaw (k : Nat) (N t p d g m c r x j : Term n) :=
  let b := chargedBody d g m c r
  Formula.imp (.eq (resultAt k N t) (.unary .succ (Target.board p d g m (.unary .succ c) r)))
    (.imp (slotBound k j) (.imp (Internal.lower (width k b) (.unary .succ x))
      (.imp (Internal.lower j (level k b x)) (roofResult k N t p b x j))))

def requestInPRA (k : Nat) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (requestLaw k (.var 9) (.var 8) (.var 7) (.var 6) (.var 5)
        (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))) := by
  apply Proof.allIntro
  apply Proof.allIntro
  apply Proof.allIntro
  apply Proof.allIntro
  apply Proof.allIntro
  apply Proof.allIntro
  apply Proof.allIntro
  apply Proof.allIntro
  apply Proof.allIntro
  apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (supply (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) assumeEq))))

end TimeTravelZF.Inaccessible.Deduction.Permanent
