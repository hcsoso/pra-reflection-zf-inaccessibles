import TimeTravelZF.KeepSequence

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

/-- g is the old tape and h is the whole tape after the local block.
The block itself is stored newest move first. -/
structure Played (Δ : List (Formula n)) (N g s batch h t : Term n) where
  append : Proof Δ (.eq (.binary Batch.extend g batch) h)
  exec : Proof Δ (.eq (.ternary Batch.runBlock N (.unary .succ s) batch) (.unary .succ t))
  full : Proof Δ (valid N h t)

def empty (ok : Proof Δ (valid N g s)) : Played Δ N g s .zero g s :=
  ⟨extendNil _,runNil _ _,ok⟩

def Played.more (old : Played Δ N g s batch h t)
    (tickOk : Proof Δ (.eq (.ternary tick N (.unary .succ t) m) (.unary .succ u)))
    (ok : Proof Δ (valid N (push m h) u)) :
    Played Δ N g s (push m batch) (push m h) u :=
  ⟨(extendCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) old.append),
    (runCons _ _ _ _).eqTrans ((mapThree tick (.refl _) old.exec (.refl _)).eqTrans tickOk),ok⟩

def Played.draw (old : Played Δ N g s batch h t) (can : Birth.DrawReady Δ t x)
    (pos : Proof Δ (nonzeroTerm k)) :
    Played Δ N g s (push (Birth.action x k) batch) (push (Birth.action x k) h)
      (Birth.output N t x k) :=
  old.more ((Birth.step _ _ _ _).eqTrans (Birth.execute N can pos)) (nextDraw old.full can pos)

def Played.trip (old : Played Δ N g s batch h t)
    (guards : Guards Δ N t x z y r j a b c d past pivot w) :
    Played Δ N g s (push (Travel.move x z y r j) batch) (push (Travel.move x z y r j) h)
      (result t a d past pivot j z) :=
  old.more ((tickEq _ _ _ _ _ _ _).eqTrans (Travel.execute guards)) (nextTrip old.full guards)

def nonempty (m batch : Term n) : Proof Δ (nonzeroTerm (size (push m batch))) :=
  liveEq (sizeCons _ _).symmEq (.succNotZero _)

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
