import TimeTravelZF.RoofReady

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def loop (N s k : Term n) := Term.ternary Draw.roofRun k s N
def roofStep : Program 2 := Program.birth.apply₃ (.proj 1) (.proj 0) (constNat 2 0)
def body : Program 4 := roofStep.apply₂ (.proj 1) (.proj 3)

def loopZero (N s : Term n) : Proof Δ (.eq (loop N s .zero) s) := by
  let ys : Fin 2 → Term n := Fin.cases s (Fin.cases N Fin.elim0)
  exact (Proof.equation (.recZero (.proj 0) body ys)).eqTrans (.equation (.proj 0 ys))

def loopNext (N s k : Term n) :
    Proof Δ (.eq (loop N s (.unary .succ k)) (roof N (loop N s k))) := by
  let ys : Fin 2 → Term n := Fin.cases s (Fin.cases N Fin.elim0)
  let zs : Fin 4 → Term n := Fin.cases k (Fin.cases (loop N s k) ys)
  let ws : Fin 2 → Term n := Fin.cases (loop N s k) (Fin.cases N Fin.elim0)
  have run : Proof Δ (.eq (loop N s (.unary .succ k)) (.app body zs)) :=
    .equation (.recSucc (.proj 0) body ys k)
  exact run.eqTrans ((binaryComp roofStep (.proj 1) (.proj 3) zs
    (.equation (.proj 1 zs)) (.equation (.proj 3 zs))).eqTrans
      (ternaryComp Program.birth (.proj 1) (.proj 0) _ ws
        (.equation (.proj 1 ws)) (.equation (.proj 0 ws)) (numeralEquation ws 0)))

def finish (N s k : Term n) :
    Proof Δ (.eq (loop N s (.unary .succ (.unary .succ k))) (two N (loop N s k))) :=
  (loopNext _ _ _).eqTrans (mapThree Program.birth (.refl _) (loopNext _ _ _) (.refl _))

def transport {past pivot : Term n} (e : Proof Δ (.eq u s))
    (h : Reserve Δ N s y t i b c past pivot r) :
    Reserve Δ N u y t i b c past pivot r := by
  have ds := mapOne .leftCode (mapOne .rightCode e)
  exact ⟨⟨(mapTwo Lists.lookup ds (.refl _)).eqTrans h.live.key,
    (mapTwo Lists.lookup ds (.refl _)).eqTrans h.live.mark,h.live.shape⟩,
    (mapTwo Lists.lookup (mapOne .leftCode e) (.refl _)).eqTrans h.page,
    h.origin,h.full,h.creditBound⟩

def afterLoop (N s k : Term n) :
    let p := loop N s k
    Reserve Δ N (loop N s (.unary .succ (.unary .succ k)))
      (count p) (.unary .succ (count p)) (count p) (fresh N p) (mark N p)
      (snd (roof N p)) (fresh N p) N :=
  transport (finish N s k) (reserve N (loop N s k))

def loopReady (s k : Term n) (budget : Proof Δ (Internal.lower N .one)) :
    let p := loop N s k
    Return Δ N (loop N s (.unary .succ (.unary .succ k)))
      (count p) (.unary .succ (count p)) (count p) (fresh N p) (mark N p)
      (snd (roof N p)) (fresh N p) (count p) := by
  have e := finish (Δ := Δ) N s k
  have g := mapOne .leftCode (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode e)))
  exact (afterLoop N s k).ready budget (changeMem g (liveRefl (located N (loop N s k)).key))

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
