import TimeTravelZF.CheckPreserve

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs
open Script.Scan Anchor Lowering Exit Reindex Placement Funding
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

namespace Annotation

def drawRow (y k : Term n) (old : Proof Δ (row test (world N p s) f x t)) :
    Proof Δ (row test (world N p (Birth.output N s y (.unary .succ k))) f x t) := by
  let s' := Birth.output N s y (.unary .succ k)
  let P := Formula.eq (.app guardP (args (world N p s') f x t)) .one
  refine Orient.split P ?_ ?_
  · have yes : Proof (P :: Δ) P := assumeEq
    have ok := (guardMap (world N p s) _ _ _ _).eqTrans yes
    have h := (Test.correct _ free).take ((Orient.selectYes (v := constNat 2 1) ok
      (generalEval N p s f x t)).symmEq.eqTrans (PRA.under _ old))
    rw [instantiate] at h
    have updated : Proof (P :: Δ) (claim N p s' (tl f) x t) :=
      .conjIntro (.conjLeft h) (Denials.advance y k (.conjRight h))
    rw [← instantiate] at updated
    exact Orient.selectYes yes ((generalEval N p s' f x t).eqTrans ((Test.correct _ free).give updated))
  · exact Orient.selectNo (p := guardP) (xs := args (world N p s') f x t)
      (.logical (.premise .zero)) (oneEq _)

def draw (y k : Term n) (old : Proof Δ (aligned test (world N p s) ctx xs a)) :
    Proof Δ (aligned test (world N p (Birth.output N s y (.unary .succ k))) ctx xs a) :=
  build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (drawRow y k (atRow (PRA.under _ old) assumeEq)))

variable {driver : Program 4}

def cut (old : Funding.Ready Δ driver p i g s (cutCell f ctx l r) pc w xs)
    (env : Proof Δ (aligned test (world ((source driver).budget p) p s) ctx xs a)) :
    let N := (source driver).budget p
    Proof Δ (aligned test (world N p (Exit.dst N s g)) (push (neg f) ctx)
      (Exit.saved N s g (Exit.branch pc w) xs) (push (token N s g pc w xs l) a)) :=
  insertCut old (draw (index s g) .one env)

end Annotation

end TreeScan.Travel.Inputs

end TimeTravelZF.Aux.Replay.Numeric.Internal
