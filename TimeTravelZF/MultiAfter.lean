import TimeTravelZF.MultiScheduler

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def request (batch y r frame deps arg : Term n) :=
  pair batch (pair (denial y r frame deps) arg)

def afterEq (p frame deps arg : Term n)
    (play : Played Δ N g s batch h t)
    (ret : Return Δ N t y r j a d past pivot w) :
    Proof Δ (.eq (.ternary afterCode N (pair p (.unary .succ s)) (request batch y r frame deps arg))
      (pair (push (Travel.move y r y r j) batch) (Exit.next p frame deps arg j))) := by
  let ys := input N (pair p (.unary .succ s)) (request batch y r frame deps arg)
  have budget : Proof Δ (.eq (.app (.proj 0) ys) N) := .equation (.proj 0 ys)
  have data : Proof Δ (.eq (.app (.proj 1) ys) (pair p (.unary .succ s))) := .equation (.proj 1 ys)
  have req : Proof Δ (.eq (.app (.proj 2) ys) (request batch y r frame deps arg)) :=
    .equation (.proj 2 ys)
  have moves := firstField req
  have state := (ternaryComp Batch.runBlock _ _ _ ys budget (secondField data) moves).eqTrans play.exec
  have out := (ternaryComp Numeric.invoke _ _ _ ys (firstField data) (value state)
    (secondField req)).eqTrans (invokeEq p ret frame deps arg)
  have tape := (binaryComp Batch.extend _ _ ys moves (firstField out)).eqTrans
    ((extendCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (extendNil _)))
  exact binaryComp .pairCode _ _ ys tape (secondField out)

variable {test : Program 4}

def finish (old : Synced Δ test p i g s c)
    (play : Played Δ ((source test).budget p) g s batch h t)
    (ret : Return Δ ((source test).budget p) t y r j a d past pivot w)
    (plan : Proof Δ (.eq (.ternary emit ((source test).budget p) p (Anchor.packed g s c))
      (.ternary afterCode ((source test).budget p) (pair (tableAt p) (.unary .succ s))
        (request batch y r frame deps arg)))) :
    Synced Δ test p (.unary .succ i) (push (Travel.move y r y r j) h)
      (result t a d past pivot j r) (Exit.next (tableAt p) frame deps arg j) :=
  sync old (plan.eqTrans (afterEq _ _ _ _ play ret)) (play.trip ret.guards) (nonempty _ _)

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
