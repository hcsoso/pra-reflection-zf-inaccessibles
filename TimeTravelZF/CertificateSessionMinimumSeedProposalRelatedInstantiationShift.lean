import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.Instantiation
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000


namespace ShiftLink
open NumberFormula (restrictSlots nextSlots initialSlots)

variable (op : Program 3)
def action (A : AgreementAt op) : Related.Shift where
  code := code op
  compatibleAt := fun dir => (frame op dir).same
  numbers := fun dir => (frame op dir).numbers A
  both := fun dir => (frame op dir).both _
  object := fun dir => (frame op dir).object _
  number := fun dir => (frame op dir).number _
  leaf := fun {_n _Δ _t _h _v _f _y _g} dir {_N _p _s _log _x _c} old stop => (frame op dir).leaf A old stop
  pairPoints := fun {_n _Δ _t _h _v _f _y _g} dir {_idx} bound tag => (frame op dir).pairPoints bound tag
  single := fun {_n _Δ _t _h _v _f _y _g} dir {_idx} lo hi tag => (frame op dir).single lo hi tag
  rowPoint := fun dir => (frame op dir).rowPoint
  moveJoint := fun dir old => (frame op dir).move old


def initial (reg : Proof Δ (ready f b)) (same : Proof Δ (ProofTree.Context.equalEnv w y)) :
    Proof Δ (Related.link (code op) (seed w b) .zero (Env.extended true w (value w b)) f y (D op b f .zero)) := by
  have base := pairFields.left (Γ := Δ) (size (Env.nums w)) b
  have term := pairFields.right (Γ := Δ) (size (Env.nums w)) b
  have e := (mapOne Lists.size same.conjRight.symmEq)
  have k : Proof Δ (.eq (depth y (seed w b)) .zero) :=
    (mapTwo .sub e base).eqTrans ((mapTwo .sub (.refl _) (addZero _).symmEq).eqTrans (subBound _ _))
  have obj := same.conjLeft.symmEq.eqTrans (Env.extendEq true w (value w b)).conjLeft.symmEq
  exact give op _ (.conjIntro reg.conjLeft (.conjIntro (mapThree _ (.refl _) k term)
    (.conjIntro obj (.conjIntro (replaceBound e.symmEq base.symmEq (withinSelf _))
      (change (zero f w b reg.conjRight) k term same.conjRight.symmEq (.refl _))))))

def scheme (A : AgreementAt op) : Scheme where
  formulaP := Ternary.scan (step op)
  action := action op A
  beginAt := fun reg same => initial op reg same

end ShiftLink


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
