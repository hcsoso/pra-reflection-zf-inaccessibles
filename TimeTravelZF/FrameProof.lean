import TimeTravelZF.FrameEquations

/-! Assemble PRA proof terms from local certificate deductions. A
successful replay stores one plus the board code. The replay witness
below is an arithmetic term, so no choice of a value from a semantic
existence assertion enters the proof. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA Stopping

namespace Driver
variable (c : Driver) {n : Nat} {Δ : List (Formula n)}

def verified (p i : Term n) : Formula n :=
  .eq (c.check p i (c.stage p i) (c.past p i)) .one

def preserved (p i : Term n) : Formula n :=
  .eq (c.check p (.unary .succ i) (c.update p i) (c.append p i)) .one

def saved (p i : Term n) := Term.binary
  (Program.Replay.replay seedCode boardMoves.d boardMoves.t) (c.append p i) (c.budget p)

def initialContext : List (Formula 1) := [c.data.passes (.var 0)]
def stepContext : List (Formula 2) :=
  [c.data.passes (.var 1), c.data.frame (.var 1) (.var 0)]

structure Local where
  initial : Proof c.initialContext (.eq (c.check (.var 0) .zero (c.seed (.var 0)) .zero) .one)
  maintain : Proof c.stepContext (c.verified (.var 1) (.var 0)) →
    Proof c.stepContext (c.preserved (.var 1) (.var 0))
  board : Term 2
  replay : Proof c.stepContext (c.verified (.var 1) (.var 0)) →
    Proof c.stepContext (.eq (c.saved (.var 1) (.var 0)) (.unary .succ board))

def startLegal (p : Term n) : Proof Δ (c.data.legalAt p .zero) :=
  legalStart seedCode boardMoves.d boardMoves.t c.moves (.unary c.bound p) p

def nextLegal (p i s : Term n) (ok : Proof Δ (.eq (c.saved p i) (.unary .succ s))) :
    Proof Δ (c.data.legalAt p (.unary .succ i)) := by
  let test := Program.Replay.replay seedCode boardMoves.d boardMoves.t
  let N := c.budget p
  let H := c.past p (.unary .succ i)
  have h : Proof Δ (.eq (.binary test H N) (c.saved p i)) := by
    refine Proof.replaceArgs (f := test) (xs := Fin.cases H (Fin.cases N Fin.elim0))
      (ys := Fin.cases (c.append p i) (Fin.cases N Fin.elim0)) (.refl _) ?_
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
    · exact c.nextHistory p i
    · exact .refl _
  exact legalPositive test N H s (h.eqTrans ok)

def recover : Proof c.stepContext (c.verified (.var 1) (.var 0)) := by
  have old : Proof c.stepContext (c.data.frame (.var 1) (.var 0)) :=
    .logical (.premise (.succ .zero))
  have hp : Proof c.stepContext (c.data.passes (.var 1)) := .logical (.premise .zero)
  have inv : Proof c.stepContext (.eq (.binary c.invariant (.var 1) (.var 0)) .one) :=
    .conjLeft (.impElim old hp)
  exact (Proof.symmEq (c.expose (.var 1) (.var 0) _ _ (.refl _) (.refl _))).eqTrans inv

def progress (h : c.Local) : c.data.Progress where
  start := .impIntro (.conjIntro ((c.atZero (.var 0)).eqTrans h.initial) (c.startLegal _))
  step := .impIntro (.impIntro (.conjIntro
    ((c.atStep (.var 1) (.var 0)).eqTrans (h.maintain c.recover))
    (c.nextLegal _ _ h.board (h.replay c.recover))))

def prefixes (h : c.Local) : Proof [] c.data.allFrames :=
  c.data.finitePrefixes (c.progress h)

def consistency (h : c.Local) : WithStop (onHistories boardMoves.legal) conZF :=
  boardMoves.consistency (c.progress h)

end Driver

def source (test : Program 4) : Driver :=
  let compiler := Source.compileWith Source.sourceBuilder
  ⟨pred.apply₁ Source.sourceBudget, bootTree compiler, emitTree compiler execute, test⟩

theorem source_moves (test : Program 4) : (source test).moves = Source.sourceMoves := rfl

theorem source_budget (test : Program 4) {p : Nat}
    (ok : refuteZF.eval (Fin.cases p Fin.elim0) = 1) :
    (source test).bound.eval (Fin.cases p Fin.elim0) + 1 =
      Source.sourceBudget.eval (Fin.cases p Fin.elim0) := by
  change (pred.apply₁ Source.sourceBudget).eval _ + 1 = _
  rw [app₁, eval_pred, Nat.sub_add_cancel (Source.source_positive ok)]

end TimeTravelZF.Aux.Replay.Numeric.Internal
