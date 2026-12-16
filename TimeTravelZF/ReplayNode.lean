import TimeTravelZF.TableIndex

/-! The child history is a node whose left coordinate is the previous
history. The table induction recovers its actual saved state. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA Stopping

variable {n : Nat} {Δ : List (Formula n)}

def Fields.entryNode (c : Fields) (base f step : Program 3) (h m N : Term n) :
    let i := Term.binary .nodeCode h m
    let x : Program 3 := .proj 0
    let off := pred.apply₁ x
    let s := readTable.apply₃ x (.proj 1) (leftCode.apply₁ off)
    let next := f.apply₃ (.proj 2) s (rightCode.apply₁ off)
    Proof Δ (.eq (.ternary (ifZero.apply₃ x base next) i (.binary (paramTable step) i N) N)
      (.ternary f N (.binary (paramCourse step) h N) m)) := by
  let i := Term.binary .nodeCode h m
  let t := Term.binary (paramTable step) i N
  let xs : Fin 3 → Term n := Fin.cases i (Fin.cases t (Fin.cases N Fin.elim0))
  let off := pred.apply₁ (.proj 0 : Program 3)
  have hi : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have hp := (unaryComp .pred _ xs hi).eqTrans
    ((mapOne .pred (nodeEq h m)).eqTrans (predSucc _))
  have hx := (unaryComp .leftCode off xs hp).eqTrans (c.left h m)
  have hy := (unaryComp .rightCode off xs hp).eqTrans (c.right h m)
  have state := (ternaryComp .readTable _ (.proj 1) _ xs hi (.equation (.proj 1 xs)) hx).eqTrans
    (c.readParent step h m N)
  exact takeSucc _ base _ xs (hi.eqTrans (nodeEq h m))
    (ternaryComp f (.proj 2) _ _ xs (.equation (.proj 2 xs)) state hy)

def Fields.replayNode (c : Fields) (seed : Program 1) (d t : Program 3) (h m N : Term n) :
    let r := Program.Replay.replay seed d t
    Proof Δ (.eq (.binary r (.binary .nodeCode h m) N)
      (.ternary (Program.Replay.advance d t) N (.binary r h N) m)) := by
  let step := Program.Replay.entry seed d t
  let q : Program 3 := .proj 2
  let base := ifZero.apply₃ q (constNat 3 0) (succ.apply₁ (seed.apply₁ q))
  exact (courseEquation step _ N).eqTrans
    (c.entryNode base (Program.Replay.advance d t) step h m N)

namespace Driver
variable (c : Driver)

def lastMove (p i : Term n) := Term.binary Batch.readMove (.unary .leftCode (c.update p i)) i

def previous (p i : Term n) := Term.binary (Program.Replay.replay seedCode boardMoves.d boardMoves.t)
  (c.past p i) (c.budget p)

def result (p i : Term n) := Term.ternary (Program.Replay.advance boardMoves.d boardMoves.t)
  (c.budget p) (c.previous p i) (c.lastMove p i)

def savedStep (fields : Fields) (p i : Term n) :
    Proof Δ (.eq (c.saved p i) (c.result p i)) :=
  fields.replayNode seedCode boardMoves.d boardMoves.t _ _ _

/-- Local board preservation can now use one move and the previous
saved state. It need not reason about the history decoder. -/
structure OneMove where
  initial : Proof c.initialContext (.eq (c.check (.var 0) .zero (c.seed (.var 0)) .zero) .one)
  maintain : Proof c.stepContext (c.verified (.var 1) (.var 0)) →
    Proof c.stepContext (c.preserved (.var 1) (.var 0))
  board : Term 2
  advance : Proof c.stepContext (c.verified (.var 1) (.var 0)) →
    Proof c.stepContext (.eq (c.result (.var 1) (.var 0)) (.unary .succ board))

def toLocal (fields : Fields) (h : c.OneMove) : c.Local where
  initial := h.initial
  maintain := h.maintain
  board := h.board
  replay := fun valid => (c.savedStep fields _ _).eqTrans (h.advance valid)

def prefixesFromMove (fields : Fields) (h : c.OneMove) : Proof [] c.data.allFrames :=
  c.prefixes (c.toLocal fields h)

end Driver
end TimeTravelZF.Aux.Replay.Numeric.Internal
