import TimeTravelZF.RoofDelayed

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

variable {past pivot start moves k : Term n}

def positiveReturn (x : Term n) (h : Reserve Δ N s y t i b c past pivot r)
    (creditOk : Proof Δ (Internal.lower r .one)) (pos : Proof Δ (nonzeroTerm k)) :
    Return Δ N (output N s x k) y t i b c past pivot y := by
  have a := preserve x k h
  have e := (mapThree Draw.roofRun (Proof.impElim (zeroCases k) pos)
    (.refl (mid N s x k)) (.refl N)).eqTrans (loopNext _ _ _)
  have g := mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))
  have key := (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode e.symmEq))
    (.refl _)).eqTrans a.live.key
  exact a.ready creditOk (changeMem g (liveRefl key))

def appendDraw
    (ok : Proof Δ (.eq (.ternary Batch.runBlock N start moves) (.unary .succ s)))
    (legal : DrawReady Δ s x) (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (.eq (.ternary Batch.runBlock N start (push (action x k) moves))
      (.unary .succ (output N s x k))) :=
  (runCons _ _ _ _).eqTrans ((mapThree tick (.refl _) ok (.refl _)).eqTrans
    ((step _ _ _ _).eqTrans (execute N legal pos)))

def continueWith (frame deps arg : Term n)
    (ok : Proof Δ (.eq (.ternary Batch.runBlock N start moves) (.unary .succ s)))
    (h : Reserve Δ N s y t i b c past pivot r) (creditOk : Proof Δ (Internal.lower r .one))
    (legal : DrawReady Δ s x) (pos : Proof Δ (nonzeroTerm k)) :
    let dst := output N s x k
    let cmd := call dst (denial y t frame deps) arg
    Proof Δ (.conj
      (.eq (.ternary Batch.runBlock N start
        (.binary Batch.extend (push (action x k) moves) (fst cmd)))
        (.unary .succ (result dst b c past pivot i t)))
      (.eq (snd cmd) (restored frame deps arg i))) :=
  resumePrefix frame deps arg (appendDraw ok legal pos) (positiveReturn x h creditOk pos)

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
