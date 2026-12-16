import TimeTravelZF.PackedSchedule

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

open Arithmetic.Program.Batch

def goodTransport {x y : Term n} (e : Proof Δ (.eq x y)) (h : Proof Δ (good x)) :
    Proof Δ (good y) :=
  (mapTwo rebuild (mapOne Lists.size e.symmEq) e.symmEq).eqTrans (h.eqTrans e)

def withinTransport {s u i : Term n} (e : Proof Δ (.eq s u)) (h : Proof Δ (lower s i)) :
    Proof Δ (lower u i) := withinOf (h.eqTrans e)

def withinShift {s i : Term n} (h : Proof Δ (lower s i)) :
    Proof Δ (lower (.unary .succ s) (.unary .succ i)) :=
  withinOf ((succAdd i (.binary .sub s i)).eqTrans (mapOne .succ h))

def withinLonger {s i u b : Term n} (h : Proof Δ (lower s i))
    (e : Proof Δ (.eq u (.binary .add s b))) (pos : Proof Δ (Formula.eq b .zero).neg) :
    Proof Δ (lower u (.unary .succ i)) := by
  have hb := Proof.impElim (zeroCases b) pos
  have k := e.eqTrans ((mapTwo .add (.refl s) hb).eqTrans (addSucc _ _))
  exact withinTransport k.symmEq (withinShift (withinExtend h (.refl _)))

def pastOf (t i : Term n) := Term.unary historyOf (.binary rebuild i t)

def pastNext (t i : Term n) : Proof Δ (.eq (pastOf t (.unary .succ i))
    (.binary .nodeCode (pastOf t i) (.binary readMove t i))) :=
  (mapOne historyOf (rebuildNext i t)).eqTrans (historyCons _ _)

structure TapeFrame (Δ : List (Formula n)) (N i z h : Term n) where
  valid : Proof Δ (good (tapeOf z))
  bound : Proof Δ (lower (.unary Lists.size (tapeOf z)) i)
  past : Proof Δ (.eq h (pastOf (tapeOf z) i))
  board : Proof Δ (.eq (whole N (tapeOf z)) (boardOf z))

namespace Driver
variable (c : Driver)

def startTape (p : Term n) : TapeFrame Δ (c.budget p) .zero (c.seed p) .zero := by
  have a := c.startParts (Δ := Δ) p
  have sz := (mapOne Lists.size a.tape).eqTrans sizeNil
  have base := (mapTwo replayP (Δ := Δ) historyNil (.refl (c.budget p))).eqTrans
    (replayBase seedCode boardMoves.d boardMoves.t (.unary c.bound p))
  exact ⟨goodTransport a.tape.symmEq goodNil,
    withinTransport sz.symmEq (withinSelf _),
    ((mapOne historyOf (rebuildZero _)).eqTrans historyNil).symmEq,
    (wholeCongr _ a.tape).eqTrans (base.eqTrans a.state.symmEq)⟩

structure Emission (Δ : List (Formula n)) (p i : Term n) where
  valid : Proof Δ (good (c.batch p i))
  moves : Proof Δ (Formula.eq (.unary Lists.size (c.batch p i)) .zero).neg
  succeeds : Proof Δ (Formula.eq (c.blockState p i) .zero).neg

def nextTape (p i : Term n)
    (old : TapeFrame Δ (c.budget p) i (c.stage p i) (c.past p i))
    (out : c.Emission Δ p i) :
    TapeFrame Δ (c.budget p) (.unary .succ i) (c.update p i) (c.append p i) := by
  let t := tapeOf (c.stage p i)
  let u := tapeOf (c.update p i)
  have a := c.stepParts (Δ := Δ) p i
  have laws := batchExtension (c.budget p) t i _ out.valid
  have rest := Proof.conjRight laws
  have both := Proof.conjRight rest
  have sz := (mapOne Lists.size a.tape).eqTrans (.conjLeft laws)
  have same := (mapTwo rebuild (.refl i) a.tape).eqTrans (.impElim (.conjLeft both) old.bound)
  have hist := old.past.eqTrans (mapOne historyOf same.symmEq)
  refine ⟨goodTransport a.tape.symmEq (.impElim (.conjLeft rest) old.valid),
    withinLonger old.bound sz out.moves,
    (mapTwo .nodeCode hist (.refl (c.lastMove p i))).eqTrans (pastNext u i).symmEq, ?_⟩
  exact (wholeCongr _ a.tape).eqTrans ((Proof.conjRight both).eqTrans
    ((mapThree runBlock (.refl _) old.board (.refl _)).eqTrans a.state.symmEq))

def scheduledSuccess (p i : Term n)
    (next : TapeFrame Δ (c.budget p) (.unary .succ i) (c.update p i) (c.append p i))
    (ok : Proof Δ (Formula.eq (c.blockState p i) .zero).neg) :
    Proof Δ (.eq (c.result p i) (.unary .succ (.unary .pred (c.result p i)))) := by
  have actual := next.board.eqTrans (c.stepParts p i).state
  have live : Proof Δ (Formula.eq (whole (c.budget p) (tapeOf (c.update p i))) .zero).neg :=
    .impIntro (.impElim (PRA.under _ ok)
      ((PRA.under _ actual.symmEq).eqTrans (.logical (.premise .zero))))
  have success := prefixSuccess _ _ _ next.valid next.bound live
  have saved := (mapTwo replayP next.past (.refl (c.budget p))).symmEq.eqTrans
    (c.savedStep pairFields p i)
  exact .impElim (zeroCases _) (.impIntro (.impElim (PRA.under _ success)
    ((PRA.under _ saved).eqTrans (.logical (.premise .zero)))))

/-- Local source obligations. The history and the chosen board witness are
derived from the emitted batch, even when it runs ahead of the schedule. -/
structure BatchCertificate where
  initial : Proof c.initialContext (.eq (c.check (.var 0) .zero (c.seed (.var 0)) .zero) .one)
  recoverTape : Proof c.stepContext (c.verified (.var 1) (.var 0)) →
    TapeFrame c.stepContext (c.budget (.var 1)) (.var 0)
      (c.stage (.var 1) (.var 0)) (c.past (.var 1) (.var 0))
  emitBlock : Proof c.stepContext (c.verified (.var 1) (.var 0)) →
    c.Emission c.stepContext (.var 1) (.var 0)
  maintain : Proof c.stepContext (c.verified (.var 1) (.var 0)) →
    TapeFrame c.stepContext (c.budget (.var 1)) (.unary .succ (.var 0))
      (c.update (.var 1) (.var 0)) (c.append (.var 1) (.var 0)) →
    Proof c.stepContext (c.preserved (.var 1) (.var 0))

def fromBatch (cert : c.BatchCertificate) : c.OneMove where
  initial := cert.initial
  maintain := fun h => cert.maintain h (c.nextTape _ _ (cert.recoverTape h) (cert.emitBlock h))
  board := .unary .pred (c.result (.var 1) (.var 0))
  advance := fun h =>
    let out := cert.emitBlock h
    c.scheduledSuccess _ _ (c.nextTape _ _ (cert.recoverTape h) out) out.succeeds

end Driver

def batchPrefixes (test : Program 4) (h : (source test).BatchCertificate) :
    Proof [] (source test).data.allFrames :=
  sourcePrefixes test ((source test).fromBatch h)

def batchConsistency (test : Program 4) (h : (source test).BatchCertificate) :
    Stopping.WithStop (Stopping.onHistories boardMoves.legal) Stopping.conZF :=
  sourceConsistency test ((source test).fromBatch h)

end TimeTravelZF.Aux.Replay.Numeric.Internal
