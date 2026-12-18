import TimeTravelZF.BoundaryPasteEquation
import TimeTravelZF.BoundaryReduction
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.Script.Counter.Evaluation

namespace Base
variable {n : Nat} {Δ : List (Formula n)} {p i b t : Term n}

/-- The stopping interface stores the predecessor of the actual budget. -/
def compiled (d : Data) (g : GameCode) (f : Program 3) : Data :=
  { d with game := g, schedule := f, budgetPred := Program.succ.apply₁ d.budgetPred }

def changeBudget (g : GameCode) (f : Program 3) (eq : Proof Δ (.eq b t))
    (h : Proof Δ (g.accepts f t p i)) : Proof Δ (g.accepts f b p i) :=
  (mapTwo g.legal (mapOne .succ eq) (mapThree (Stopping.history g.snoc f)
    (.refl _) (mapOne .succ eq) (.refl _))).eqTrans h

def frameMap (d : Data) (g : GameCode) (f : Program 3) (h : AtAll d.game g d.schedule f)
    (old : Proof Δ (d.frame p i)) : Proof Δ ((compiled d g f).frame p i) := by
  let P := d.passes p
  have passed := Proof.impElim (PRA.under P old) assumeEq
  have next := h (.unary d.budgetPred p) p i (.conjRight passed)
  let ys : Fin 1 → Term n := Fin.cases p Fin.elim0
  have eq := unaryComp (Δ := P :: Δ) .succ d.budgetPred ys (.refl _)
  exact .impIntro (.conjIntro (.conjLeft passed) (changeBudget g f eq next))

private theorem casesPos {k : Nat} {α : Type} {a : α} {next : Fin k → α} {i : Fin (k+1)}
    (h : i ≠ 0) : Fin.cases a next i = next (i.pred h) := by
  refine Fin.cases (fun hx => False.elim (hx rfl)) ?_ i h
  intro j hj
  rfl

def prefixMap (d : Data) (g : GameCode) (f : Program 3) (h : AtAll d.game g d.schedule f) :
    Proof [] (.imp d.allFrames (compiled d g f).allFrames) := by
  refine .impIntro (.allIntro (.allIntro ?_))
  let Γ := [d.allFrames.weaken.weaken]
  have hs : Proof Γ d.allFrames.weaken.weaken := .logical (.premise .zero)
  have hp : Proof Γ (.all (d.frame (.var 2) (.var 0))) := by
    simpa (disch := decide) [casesPos,Data.allFrames,Data.frame,Data.passes,Data.legalAt,
      GameCode.accepts,Formula.weaken,Formula.instantiate,Formula.rename,Formula.subst,
      Term.rename,Term.subst,Fin.cases_zero,Fin.cases_succ] using Proof.allElim (.var 1) hs
  have hi : Proof Γ (d.frame (.var 1) (.var 0)) := by
    simpa (disch := decide) [casesPos,Data.frame,Data.passes,Data.legalAt,GameCode.accepts,
      Formula.instantiate,Formula.subst,Term.subst,Fin.cases_zero,Fin.cases_succ] using
      Proof.allElim (.var 0) hp
  exact frameMap d g f h hi

def data := compiled ZFReduction.replayData (game 0) (Zero.PR.translator ZFReduction.replayData.schedule)

noncomputable def prefixes : Proof [] data.allFrames :=
  .impElim (prefixMap ZFReduction.replayData (game 0) _
    (transferAt Sequence.Paste.simulation ZFReduction.replayData.schedule)) ZFReduction.prefixes

def stopTransfer (f : Program 3) :
    Proof [] (.imp (stop (game 0) (Zero.PR.translator f)) (stop original f)) :=
  stopMap original (game 0) f (Zero.PR.translator f) (transferAt Sequence.Paste.simulation f)

def stopping := stop (game 0) data.schedule

noncomputable def consistencyInPRA : Proof [] (.imp stopping conZF) :=
  .impIntro (.impElim (.impElim (PRA.under stopping data.eliminate)
    (.logical (.premise .zero))) (PRA.under stopping prefixes))

noncomputable def consistency : WithStop (game 0) conZF :=
  .mp (.pra consistencyInPRA) (.instanceFor data.schedule)

noncomputable def piOneInPRA {k : Nat} {δ : Signed.Formula} (r : Nat)
    (h : Graph.Bounded.Matrix δ) (ok : (ZFReduction.Prefix.all r δ).arity ≤ k) :
    Proof [] (.imp stopping (Reflection.instanceAt k (ZFReduction.Prefix.all r δ))) :=
  .impIntro (.impElim (PRA.under stopping (ZFReduction.Prefix.fromConsistency r h ok))
    (.impElim (PRA.under stopping consistencyInPRA) (.logical (.premise .zero))))

noncomputable def reflectPiOne {k : Nat} {δ : Signed.Formula} (r : Nat)
    (h : Graph.Bounded.Matrix δ) (ok : (ZFReduction.Prefix.all r δ).arity ≤ k) :
    WithStop (game 0) (Reflection.instanceAt k (ZFReduction.Prefix.all r δ)) :=
  .mp (.pra (piOneInPRA r h ok)) (.instanceFor data.schedule)

end Base
end TimeTravelZF.Inaccessible.Deduction
