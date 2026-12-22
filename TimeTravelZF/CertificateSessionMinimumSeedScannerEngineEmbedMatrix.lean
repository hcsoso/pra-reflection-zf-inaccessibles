import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineEmbedLink
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Agreement hiding project
open Scan.MP
open Translation (split leftAt rightAt fromLeft fromRight fromTail)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {p q a b : Term n}
open TreeScan.Travel.Inputs (Test.code Test.correct)
open BodyInduction (Closed holds)

namespace Embed
open TreeScan
open ZF.Bisimulation
open Inaccessible

open SourceProgram.Checked (run runMove runOk tagEq pairEq taggedAt pairedAt ok tagOk pairOk)
open SourceProgram (literal)
open Translation (leftAt rightAt)

def matrixSlot (ctx : Proof Δ (envOk (.unary .succ x) g)) (h : Proof Δ (Sequence.prepared x a b))
    (init : Row Δ (.unary .succ x) g (Carry.position x a b .zero)) :
    Row Δ (.unary .succ x) g (Carry.member a (Carry.current x a b x)) := by
  let r := Carry.positionAt ctx h init (withinSelf x)
  have e := (recBase (Δ := Δ) a (.proj 0) (TupleCode.stepFor TupleCode.layer)).eqTrans (.equation (.proj 0 _))
  exact r.cast (Carry.moveMember ((mapTwo TupleCode.blocks (diffSelf x) (.refl _)).eqTrans e) (.refl _))

def bodyEq : Proof hypotheses (.eq MatrixCode.bodyTerm Expose.matrix) :=
  binaryComp MatrixCode.shape (ArithmeticTranslation.bodyAt valuePair) _ (slots (.var 0) (.var 1))
    (.refl _) (.equation (.zero _))

def matrixHit {G : Term 2} (k : Nat) (ctx : Proof hypotheses (envOk width G)) :
    Row hypotheses width G (Links.has GroupCode.matrix (GroupCode.log k)) := by
  let h := Sequence.preparedAt k
  let r := matrixSlot ctx h (Carry.rootSlot k ctx)
  let p := matrixLink ctx (show Proof hypotheses (Uniform.admissible (.var 0) (.var 1))
    from .logical (.premise .zero))
  exact atMember ctx (moveExpr bodyEq.symmEq h.conjLeft) (Sequence.contextOk k) p
    (r.cast (Carry.moveMember bodyEq (.refl _)))

end Embed
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
