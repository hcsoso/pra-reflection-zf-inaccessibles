import TimeTravelZF.ArchivePage

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past : Term n}

def relink (link : Link N s out) (old : Proof Δ (row Annotation.test (world N p s) f x t)) :
    Proof Δ (row Annotation.test (world N p out) f x t) := by
  let P := Formula.eq (.app guardP (args (world N p out) f x t)) .one
  refine Orient.split P ?_ ?_
  · have yes : Proof (P :: Δ) P := assumeEq
    have ok := (guardMap (world N p s) _ _ _ _).eqTrans yes
    have h := (Test.correct _ free).take ((Orient.selectYes (v := constNat 2 1) ok
      (generalEval N p s f x t)).symmEq.eqTrans (PRA.under _ old))
    rw [instantiate] at h
    have use := Proof.conjRight h
    have updated : Proof (P :: Δ) (claim N p out (tl f) x t) :=
      .conjIntro (.conjLeft h) (.conjIntro (.conjLeft use) (link (.conjRight use)))
    rw [← instantiate] at updated
    exact Orient.selectYes yes ((generalEval N p out f x t).eqTrans ((Test.correct _ free).give updated))
  · exact Orient.selectNo (p := guardP) (xs := args (world N p out) f x t)
      (.logical (.premise .zero)) (oneEq _)

def env (N p s ctx xs a : Term n) := aligned Annotation.test (world N p s) ctx xs a

def relocate (link : Link N s out) (old : Proof Δ (env N p s ctx xs a)) :
    Proof Δ (env N p out ctx xs a) :=
  build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (relink link (atRow (PRA.under _ old) assumeEq)))

def frozen (N p s u ctx xs a : Term n) := env N p (view s u) ctx xs a

def freeze (g : Term n) (old : Proof Δ (env N p s ctx xs a)) :
    Proof Δ (frozen N p (Exit.dst N s g) (Exit.page N s g) ctx xs a) :=
  relocate (capture _ _ _) old

def waitDraw (x k : Term n) (old : Proof Δ (frozen N p s u ctx xs a)) :
    Proof Δ (frozen N p (Birth.output N s x k) u ctx xs a) :=
  relocate (draw _ _ _ _ _) old

def waitTrip (b d w r j z : Term n) (old : Proof Δ (frozen N p s u ctx xs a)) :
    Proof Δ (frozen N p (result s b d w r j z) u ctx xs a) :=
  relocate (trip _ _ _ _ _ _ _ _ _) old

def recover (b d v j z : Term n) (old : Proof Δ (frozen N p s u ctx xs a)) :
    Proof Δ (env N p (result s b d u v j z) ctx xs a) :=
  relocate (resume _ _ _ _ _ _ _ _) old

end TreeScan.Travel.Inputs.Archive

end TimeTravelZF.Aux.Replay.Numeric.Internal
