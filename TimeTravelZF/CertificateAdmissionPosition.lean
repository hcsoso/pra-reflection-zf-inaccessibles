
import TimeTravelZF.CertificateAdmissionIssued

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Template (Row HistoryRow pairMove)
open Walk (Action)
variable {n : Nat} {Δ : List (Formula n)} {w g a b t x y p : Term n}
variable {L : HistoryInduction.Language} {f : Program 1}
set_option maxHeartbeats 2000000

namespace Route

open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs.Test (correct)
variable {s e u r : Term n}


namespace Enumeration
open Plan Translation
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Indexed (X W fetch scan)

open TreeScan.Travel (cat drop catCons)
open TreeScan.Travel.Placement (joinLaw joinRules dropWidth)
variable {d i j l r : Term n}

open TreeScan (replaceBound diffLive incBound)
open TreeScan.Travel.Anchor (sizeLaw sizeRules)

open Bounds (inForm)
open Script.Scan (needLive nonzeroTerm)
open ArityProgram (formulaArity)
variable {C : Formula n}



open TreeScan (extendBound maxBounds larger)
open Script.Scan (scopeValue)

open TreeScan (fitOfGap)
open TreeScan.Travel (cellSlot)
open Compiler (permitted limitMove)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply (issuedKey)

def permittedAt (source : Proof Δ (Uniform.admissible w x))
    (pos : Proof Δ (position (catalogue x) d a)) (valid : Proof Δ (inForm i a)) :
    Proof Δ (permitted w x a (issuedKey d)) := by
  let j := Term.unary .succ d
  have h := next (expand pos (localPair valid))
  have tail := (mapOne headP h).eqTrans (pairFields.headNode _ _)
  have f : Proof Δ (focus (catalogue x) j (cons .zero a)) :=
    .conjIntro ((mapTwo .nodeCode (.refl _) tail).eqTrans h.symmEq) (pairFields.tailNode _ _)
  have span : Proof Δ (covers j .zero x) :=
    .conjIntro (fitOfGap (zeroAdd _)) (replaceBound (zeroAdd _).symmEq (.refl _)
      (TreeScan.Travel.Grid.inside (cellSlot h)))
  have selected := (arrive f (Bounds.initial source) span).conjRight.conjRight
  have off := cancelFirst (Δ := Δ) (.numeral 10) j
  have origin := (mapOne .pred off).eqTrans (predSucc _)
  have live := Bounds.transport (mapOne formulaArity (pairFields.headNode .zero a)) selected
  exact .conjIntro source (.conjIntro (positionMove (.refl _) origin.symmEq pos)
    (.conjIntro (Descent.widen (limitMove w x off).symmEq live)
      (mapTwo .add (.refl (.numeral 10)) (mapOne .succ origin.symmEq))))

end Enumeration
end Route
end TimeTravelZF.Arithmetic.Certificate.AnswerCode
