import TimeTravelZF.RoofDraw

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

/-- For any k+2 draw, take the key and marker created by its last
two roofs. Use the move emitted by the numerical call program. -/
def invoke (N s x k frame deps arg : Term n) :=
  let y := count (prior N s x k)
  call (post N s x k) (denial y (.unary .succ y) frame deps) arg

def sequence (N s x k frame deps arg : Term n) :=
  Term.binary Batch.extend (tape x (lengthTwo k)) (fst (invoke N s x k frame deps arg))

def returned (N s x k : Term n) :=
  let p := prior N s x k
  result (post N s x k) (fresh N p) (mark N p) (snd (roof N p))
    (fresh N p) (count p) (.unary .succ (count p))

def tapeEq (s x k frame deps arg : Term n) (budget : Proof Δ (Internal.lower N .one)) :
    let y := count (prior N s x k)
    Proof Δ (.eq (sequence N s x k frame deps arg)
      (push (move y (.unary .succ y) y (.unary .succ y) y) (tape x (lengthTwo k)))) := by
  let y := count (prior N s x k)
  let z := Term.unary .succ y
  have eq := Env.returnEq (Δ := Δ) (post N s x k) y z frame deps arg
  have m := ((mapOne .leftCode eq).eqTrans (pairFields.left _ _)).eqTrans
    (drawReturn s x k budget).tape
  exact (mapTwo Batch.extend (.refl _) m).eqTrans ((extendCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (extendNil _)))

def runSequence (k frame deps arg : Term n) (h : DrawReady Δ s x)
    (budget : Proof Δ (Internal.lower N .one)) :
    Proof Δ (.conj
      (.eq (.ternary Batch.runBlock N (.unary .succ s) (sequence N s x k frame deps arg))
        (.unary .succ (returned N s x k)))
      (.eq (snd (invoke N s x k frame deps arg))
        (restored frame deps arg (count (prior N s x k))))) := by
  have moved := drawBlock (k := lengthTwo k) N h (Δ := Δ) (.succNotZero _)
  have r := drawReturn s x k budget
  have eq := tapeEq s x k frame deps arg budget
  refine .conjIntro ?_ (.conjRight (r.execute frame deps arg))
  exact (mapThree Batch.runBlock (.refl _) (.refl _) eq).eqTrans
    ((runCons _ _ _ _).eqTrans ((mapThree tick (.refl _) moved (.refl _)).eqTrans
      ((tickEq _ _ _ _ _ _ _).eqTrans (Travel.execute r.guards))))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
