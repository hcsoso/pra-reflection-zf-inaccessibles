import TimeTravelZF.RoofPreserve

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

variable {past pivot start moves w : Term n}

/-- A checked prefix may be extended by the actual instruction emitted
by the saved denial. Its restored argument is shifted by the original
history length plus one, even if the live endpoints have moved. -/
def resumePrefix (frame deps arg : Term n)
    (ok : Proof Δ (.eq (.ternary Batch.runBlock N start moves) (.unary .succ s)))
    (rtn : Return Δ N s y t i b c past pivot w) :
    let cmd := call s (denial y t frame deps) arg
    Proof Δ (.conj
      (.eq (.ternary Batch.runBlock N start (.binary Batch.extend moves (fst cmd)))
        (.unary .succ (result s b c past pivot i t)))
      (.eq (snd cmd) (restored frame deps arg i))) := by
  have eq := Env.returnEq (Δ := Δ) s y t frame deps arg
  have m := ((mapOne .leftCode eq).eqTrans (pairFields.left _ _)).eqTrans rtn.tape
  have e := (mapTwo Batch.extend (.refl moves) m).eqTrans ((extendCons _ _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (extendNil _)))
  refine .conjIntro ?_ (.conjRight (rtn.execute frame deps arg))
  exact (mapThree Batch.runBlock (.refl _) (.refl _) e).eqTrans
    ((runCons _ _ _ _).eqTrans ((mapThree tick (.refl _) ok (.refl _)).eqTrans
      ((tickEq _ _ _ _ _ _ _).eqTrans (Travel.execute rtn.guards))))

def delayed (k frame deps arg : Term n)
    (h : Reserve Δ N s y t i b c past pivot r) (creditOk : Proof Δ (Internal.lower r .one))
    (legal : DrawReady Δ s x) :
    let len := Term.unary .succ k
    let dst := output N s x len
    let cmd := call dst (denial y t frame deps) arg
    Proof Δ (.conj
      (.eq (.ternary Batch.runBlock N (.unary .succ s)
        (.binary Batch.extend (tape x len) (fst cmd)))
        (.unary .succ (result dst b c past pivot i t)))
      (.eq (snd cmd) (restored frame deps arg i))) :=
  resumePrefix frame deps arg (drawBlock N legal (.succNotZero k)) (later x k h creditOk)

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
