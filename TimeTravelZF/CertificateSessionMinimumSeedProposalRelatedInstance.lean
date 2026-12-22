import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedRows
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstanceChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.NumberFormula
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
namespace ShiftLink

def action : Related.Shift where
  code := code
  compatibleAt := fun dir => (frame dir).same
  numbers := fun dir => (frame dir).numbers
  both := fun dir => (frame dir).both _
  object := fun dir => (frame dir).object _
  number := fun dir => (frame dir).number _
  leaf := fun {_n _Δ _t _h _v _f _y _g} dir {_N _p _s _log _x _c} old stop => (frame dir).leaf old stop
  pairPoints := fun {_n _Δ _t _h _v _f _y _g} dir {_idx} bound tag => (frame dir).pairPoints bound tag
  single := fun {_n _Δ _t _h _v _f _y _g} dir {_idx} lo hi tag => (frame dir).single lo hi tag
  rowPoint := fun dir => (frame dir).rowPoint
  moveJoint := fun dir old => (frame dir).move old

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Thin

def initial (reg : Proof Δ (NumberLift.fixed g)) (y a : Term n) :
    Proof Δ (Related.link code (NumericRows.base y) .zero (Env.extended true y a)
      (.unary LiftNumber.number g) y g) := by
  have eq : Proof Δ (.eq (depth y (NumericRows.base y)) .zero) :=
    (mapTwo .sub (.refl _) (addZero _).symmEq).eqTrans (subBound _ _)
  have init : Proof Δ (.eq (.unary LiftNumber.number g) (D g .zero)) :=
    binaryComp (Indexed.scan NumberLift.action) (.proj 0) (.zero 1) (Fin.cases g Fin.elim0)
      (.equation (.proj 0 _)) (.equation (.zero _))
  exact give _ (.conjIntro reg (.conjIntro ((mapTwo _ (.refl _) eq).eqTrans init.symmEq)
    (.conjIntro (Env.extendEq true y a).conjLeft.symmEq
      (.conjIntro (withinSelf _) (reindex eq (initialSlots _ _ _))))))

/-- Every occupied slot of a canonical context starts its own transformation
at the original owner's numerical base length. -/
def start : NumericRows.Start where
  action := action
  ready := NumberLift.canonical
  beginAt := fun reg live => initial (NumberLift.atIndex reg live)

end ShiftLink
end ProofTree.Path.Retain.Related.NumberFormula
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
