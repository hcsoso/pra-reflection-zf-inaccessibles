import TimeTravelZF.RoofPermit

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Birth
open Script.Scan Grid
variable {s N g h x y t a b c d i j r u v : Term n}

def mid (N s x k : Term n) := Term.ternary Draw.insertRun k
  (pair (.app Code.prepare (args N s x k)) x) N
def output (N s x k : Term n) := loop N (mid N s x k) k
def action (x k : Term n) := push .zero (pair x k)
def tape (x k : Term n) := push (action x k) .zero

variable {k : Term n}

def execute (N : Term n) (h : DrawReady Δ s x) (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (.eq (.ternary Draw.program N s (pair x k)) (.unary .succ (output N s x k))) := by
  let ys := args N s x k
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have f := projections (Δ := Δ) N s x k
  have ins := ternaryComp Draw.insertRun _ _ _ ys f.length
    (binaryComp .pairCode Code.prepare _ ys (.refl _) f.start) hn
  have endState := ternaryComp Draw.roofRun _ _ _ ys f.length ins hn
  exact Orient.selectYes (admissible N h pos)
    (Orient.selectYes (allowed N k h.allowed) (unaryComp .succ _ ys endState))

def step (N s x k : Term n) : Proof Δ (.eq (.ternary tick N (.unary .succ s) (action x k))
    (.ternary Draw.program N s (pair x k))) := by
  let ys := input N (.unary .succ s) (action x k)
  have hn : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have hs : Proof Δ (.eq (.app (.proj 1) ys) (.unary .succ s)) := .equation (.proj 1 ys)
  have hm : Proof Δ (.eq (.app (.proj 2) ys) (action x k)) := .equation (.proj 2 ys)
  have tag := (firstEq hm).eqTrans (headEq _ _)
  have payload := (moreEq hm).eqTrans (tailEq _ _)
  exact takeSucc _ _ _ ys hs (takeSucc _ _ _ ys (hm.eqTrans (nodeEq _ _))
    (takeZero _ _ _ ys tag (ternaryComp Draw.program _ _ _ ys hn (value hs) payload)))

def drawBlock (N : Term n) (h : DrawReady Δ s x) (pos : Proof Δ (nonzeroTerm k)) :
    Proof Δ (.eq (.ternary Batch.runBlock N (.unary .succ s) (tape x k))
      (.unary .succ (output N s x k))) :=
  (runCons _ _ _ _).eqTrans ((mapThree tick (.refl _) (runNil _ _) (.refl _)).eqTrans
    ((step _ _ _ _).eqTrans (execute N h pos)))

def lengthTwo (k : Term n) := Term.unary .succ (.unary .succ k)
def prior (N s x k : Term n) := loop N (mid N s x (lengthTwo k)) k
def post (N s x k : Term n) := output N s x (lengthTwo k)

def drawReserve (N s x k : Term n) :
    let p := prior N s x k
    Reserve Δ N (post N s x k) (count p) (.unary .succ (count p)) (count p)
      (fresh N p) (mark N p) (snd (roof N p)) (fresh N p) N :=
  afterLoop N (mid N s x (lengthTwo k)) k

def drawReturn (s x k : Term n) (budget : Proof Δ (Internal.lower N .one)) :
    let p := prior N s x k
    Return Δ N (post N s x k) (count p) (.unary .succ (count p)) (count p)
      (fresh N p) (mark N p) (snd (roof N p)) (fresh N p) (count p) :=
  loopReady (mid N s x (lengthTwo k)) k budget

end TreeScan.Travel.Birth

end TimeTravelZF.Aux.Replay.Numeric.Internal
