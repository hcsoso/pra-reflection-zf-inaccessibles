import TimeTravelZF.CertificateArchiveDispatchCases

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

def property : Formula 1 := nonObject (.var 0)
def goal (a : Term n) := Pattern.form (direct (PathFold.Packed.Vector.single (value a))) property

def move (e : Proof Δ (.eq a b)) : Proof Δ (.eq (goal a) (goal b)) :=
  sameDirect (fun i => Fin.cases (valueMove e) (fun j => Fin.elim0 j) i) property

def law (j : Nat) (ne : j ≠ 10) : Proof (n := 2) []
    (.imp (.eq (.var 0) (tagTerm j (.var 1))) (nonObject (.var 0))) :=
  .impIntro (Provenance.notObject (t := .var 1) ne (.logical (.premise .zero)))

def derive (ctx : Proof Δ (envOk w g)) (j : Nat) (ne : j ≠ 10) (lo : 6 ≤ j) (hi : j ≤ 11)
    (ht : Proof Δ (expression w t)) (r : Row Δ w g (normalized j (value a) t)) :
    Row Δ w g (goal a) := by
  have ok : ∀ i, Proof Δ (expression w (Scan.slots (value a) t i)) :=
    fun i => Fin.cases (valueOk a _) (Fin.cases ht (fun l => Fin.elim0 l)) i
  let v := directValid ok
  let h := Template.Standard.applyFixed v (fromEnv ctx) (law j ne)
  have eq : Pattern.form (direct (Scan.slots (value a) t))
      (.eq (.var 0) (tagTerm j (.var 1))) = normalized j (value a) t := by
    have cases : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 11 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [← eq] at r
  exact ⟨_,applyRow ctx (Pattern.formProof v.valid (nonObject (.var 0))) h.check r.check⟩

def equalCase (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (inForm i (cons .zero (split (.numeral 0) x y)))) :
    Row Δ w g (goal (cons .zero (split (.numeral 0) x y))) := by
  have q := needLive h
  have both := bothAt (Bounds.sameArity x y) (mask .zero
    (liveEq (Bounds.atomicArity (split (.numeral 0) x y)) q))
  have l := runOk w (quotedOk (unmask both.conjLeft))
  have r := runOk w (quotedOk (unmask both.conjRight))
  exact derive ctx 6 (by decide) (by decide) (by decide) (appTwo .pairCode l r) (equalRow (fromEnv ctx) q)

def lessCase (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (inForm i (cons .zero (split (.numeral 1) x y)))) :
    Row Δ w g (goal (cons .zero (split (.numeral 1) x y))) := by
  have q := needLive h
  have both := bothAt (Bounds.lessArity x y) (mask .zero
    (liveEq (Bounds.atomicArity (split (.numeral 1) x y)) q))
  have l := runOk w (quotedOk (unmask both.conjLeft))
  have r := runOk w (quotedOk (unmask both.conjRight))
  exact derive ctx 7 (by decide) (by decide) (by decide) (appTwo .pairCode l r) (lessRow (fromEnv ctx) q)

def negCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (cons .one a))) :
    Row Δ w g (goal (cons .one a)) :=
  derive ctx 8 (by decide) (by decide) (by decide) (valueOk a w) (negRow (fromEnv ctx) (needLive h))

def binderCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (cons (.numeral 3) a))) :
    Row Δ w g (goal (cons (.numeral 3) a)) :=
  derive ctx 11 (by decide) (by decide) (by decide) (valueOk a w) (exRow (fromEnv ctx) (needLive h))

def pairCase (ctx : Proof Δ (envOk w g)) (h : Proof Δ (inForm i (split (.numeral 2) a b))) :
    Row Δ w g (goal (split (.numeral 2) a b)) :=
  derive ctx 9 (by decide) (by decide) (by decide) (appTwo .pairCode (valueOk a w) (valueOk b w))
    (andRow (fromEnv ctx) (needLive h))

end Head
end TimeTravelZF.Arithmetic.Certificate.SourceProgram.Checked