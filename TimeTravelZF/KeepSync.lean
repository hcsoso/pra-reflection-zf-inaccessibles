import TimeTravelZF.KeepReturn

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Reindex
open Script.Scan Anchor Lowering Exit
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f : Term n}

def changeTape {h' z' : Term n} (hz : Proof Δ (.eq z' z)) (hh : Proof Δ (.eq h' h))
    (a : TapeFrame Δ N i z h) : TapeFrame Δ N i z' h' := by
  have eq := mapOne .leftCode hz
  exact ⟨goodTransport eq.symmEq a.valid,withinTransport (mapOne Lists.size eq.symmEq) a.bound,
    hh.eqTrans (a.past.eqTrans (mapOne Batch.historyOf (mapTwo Internal.rebuild (.refl _) eq.symmEq))),
    (wholeCongr N eq).eqTrans (a.board.eqTrans
      (mapOne .leftCode (mapOne .rightCode hz.symmEq)))⟩

structure Synced (Δ : List (Formula n)) (test : Program 4) (p i g s c : Term n) where
  state : Proof Δ (onTape ((source test).budget p) p i g s c)
  tape : TapeFrame Δ ((source test).budget p) i ((source test).stage p i) ((source test).past p i)
  legal : Proof Δ ((source test).data.legalAt p i)

variable {test : Program 4}

def beginSync (test : Program 4) (p : Term n) :
    Synced Δ test p .zero .zero (initial ((source test).budget p)) (first p) := by
  let D := source test
  exact ⟨zeroStage _ _,changeTape (initialEquation D.boot D.emit (D.budget p) p)
    (historyBase (D.budget p) p .nodeCode D.moves) (D.startTape p),D.startLegal p⟩

def Synced.forward (old : Synced Δ test p i g s c)
    (fresh : Proof Δ (onTape ((source test).budget p) p (.unary .succ i) (push m g) t d)) :
    Synced Δ test p (.unary .succ i) (push m g) t d := by
  let D := source test
  have out := emission test old.state fresh
  have after := D.nextTape p i old.tape out
  have eq := (D.savedStep (Δ := Δ) pairFields p i).eqTrans
    (D.scheduledSuccess p i after out.succeeds)
  exact ⟨fresh,changeTape (successorEquation D.boot D.emit i (D.budget p) p)
    (D.nextHistory p i) after,D.nextLegal p i _ eq⟩

def Synced.keep (old : Synced Δ test p i g s (control 1 h ctx l pc w xs))
    (enough : Proof Δ (room s)) :
    Synced Δ test p (.unary .succ i) (moveList g s) (board ((source test).budget p) g s)
      (child l pc w (subset ctx h xs)) :=
  old.forward (keepStep old.state enough)

def Synced.cut (old : Synced Δ test p i g s (cutCtl f ctx l r pc w xs))
    (enough : Proof Δ (room s)) :
    let N := (source test).budget p
    Synced Δ test p (.unary .succ i) (Exit.moves s g) (dst N s g)
      (rightControl N s g l r pc w xs) :=
  old.forward (Reindex.cutAt old.state enough)

end TreeScan.Travel.Reindex

end TimeTravelZF.Aux.Replay.Numeric.Internal
