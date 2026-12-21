import TimeTravelZF.CertificateArchiveHead

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b : Term n} {s f k : Program 2}

open Translation (lhsLt rhsLt)
open Descent (Spec room)
open Script.Scan (passLive needZero)
open Aux.Replay.Numeric.Internal.Script.Scan (nonzeroTerm liveEq scopeValue needLive)
open TreeScan (boundArity joinValue)
open ArityProgram (termArity atomArity formulaArity)
open TreeScan.Travel.Inputs.Test (correct)
open Bounds (inForm inAtom inTerm)
variable {i m d : Term n}


open Inaccessible.Induction
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TupleSyntax (positive transfer unmask mask bothAt zeroMask)
set_option maxHeartbeats 1800000



namespace Head
open Template (Row HistoryRow)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Operand.Closure.Archive (valueMove)
open ClaimCode.Operand.Closure.Archive.Descent (sameDirect)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Numerical renaming numerical → nonObject
open Translation (split)
open TupleSyntax (bothAt unmask mask)
open TreeScan (tagTerm)
variable {g t : Term n} {L : HistoryInduction.Language}

open PathFold.Packed (selectRow)
open ClaimCode.Path.ArithmeticRead.Logic.Atomic (hd tl lhsAt rhsAt parts tagLimit)
open Descent (bump bumpNext bumpZero)
open TreeScan.Travel (fst snd)

abbrev Case (L : HistoryInduction.Language) (w g i a b : Term n) :=
  ∀ {Γ : List (Formula n)}, Proof Γ (envOk w g) → Proof Γ (inForm i a) →
    Proof Γ (.eq a b) → HistoryRow L Γ w g (goal a)

def leaf (rule : ∀ {Γ : List (Formula n)}, Proof Γ (envOk w g) →
    Proof Γ (inForm i b) → Row Γ w g (goal b)) : Case L w g i a b := by
  intro Γ ctx h e
  exact ((rule ctx (Bounds.transport (mapOne formulaArity e) h)).cast (move e).symmEq).history L

def dispatch (j : Nat) (m t : Term n)
    (yes : Case L w g i a (cons (.numeral j) t))
    (no : Case L w g i a (cons (Nat.repeat (Term.unary .succ) (j+1) (.unary .pred m)) t)) :
    Case L w g i a (cons (Nat.repeat (Term.unary .succ) j m) t) := by
  intro Γ ctx ok h
  refine selectRow m (.unary .pred m) (zeroCases m) ?_ ?_
  · have e : Proof (.eq m .zero :: Γ) (.eq m .zero) := assumeEq
    have eq := bump j e
    rw [bumpZero] at eq
    exact yes (PRA.under _ ctx) (PRA.under _ ok) ((PRA.under _ h).eqTrans (mapTwo .nodeCode eq (.refl _)))
  · let E := Formula.eq m (.unary .succ (.unary .pred m))
    have e : Proof (E :: Γ) E := assumeEq
    have eq := bump j e
    rw [bumpNext] at eq
    exact no (PRA.under E ctx) (PRA.under E ok) ((PRA.under E h).eqTrans (mapTwo .nodeCode eq (.refl _)))

def atomic (m : Term n) : Case L w g i a (cons .zero m) := by
  intro Γ ctx ok e
  have h := Bounds.transport (Bounds.atomicArity m) (Bounds.transport (mapOne formulaArity e) ok)
  have p := e.eqTrans (mapTwo .nodeCode (.refl _) (parts h))
  refine selectRow (hd m) .zero (tagLimit h) ?_ ?_
  · exact leaf (b := cons .zero (split .zero (lhsAt m) (rhsAt m))) equalCase
      (PRA.under _ ctx) (PRA.under _ ok) ((PRA.under _ p).eqTrans
        (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode assumeEq (PairRange.allPairs (tl m)).symmEq)))
  · exact leaf (b := cons .zero (split .one (lhsAt m) (rhsAt m))) lessCase
      (PRA.under _ ctx) (PRA.under _ ok) ((PRA.under _ p).eqTrans
        (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode assumeEq (PairRange.allPairs (tl m)).symmEq)))

def node (m t : Term n) : Case L w g i a (cons m t) := by
  refine dispatch 0 m t (atomic t) ?_
  refine dispatch 1 _ t (leaf negCase) ?_
  refine dispatch 2 _ t ?_ ?_
  · intro Γ ctx ok e
    exact leaf (b := split (.numeral 2) (fst t) (snd t)) pairCase ctx ok
      (e.eqTrans (mapTwo .nodeCode (.refl _) (PairRange.allPairs t).symmEq))
  refine dispatch 3 _ t (leaf binderCase) ?_
  intro Γ ctx h e
  exact ⟨.zero,.absurd (.impElim (needLive (Bounds.transport (mapOne formulaArity e) h))
    (Bounds.overflow Bounds.formRows _ t))⟩

def certificate (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i a)) :
    HistoryRow L Δ w g (goal a) := by
  have nz : Proof Δ (nonzeroTerm a) :=
    .impIntro (.impElim (PRA.under _ (needLive h))
      ((mapOne formulaArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.formRows)))
  exact node (hd a) (tl a) ctx h (PairRange.nonempty nz).symmEq

end Head
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked