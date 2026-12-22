import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationJoint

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

def reads (r k b x y : Term n) :=
  Formula.conj (SlotMap.reads liftIndex r k .zero x y)
    (.conj (NumberLift.term b)
      (.eq (Env.get y k) (.binary numberValue b (.binary Lists.drop k x))))

def narrow (ok : Proof Δ (reads r k b x y)) (le : Proof Δ (Internal.lower r i)) :
    Proof Δ (reads i k b x y) :=
  .conjIntro (restrictSlots ok.conjLeft le) ok.conjRight

def change (ok : Proof Δ (reads r k b x y)) (ek : Proof Δ (.eq d k)) (eb : Proof Δ (.eq a b))
    (ex : Proof Δ (.eq u x)) (ey : Proof Δ (.eq v y)) : Proof Δ (reads r d a u v) :=
  .conjIntro (NumberFormula.ShiftLink.reindex ek
    (SlotMap.change ex.symmEq ey.symmEq ok.conjLeft))
    (.conjIntro (NumberLift.termRewrite eb ok.conjRight.conjLeft)
      ((mapTwo getDefault ey ek).eqTrans (ok.conjRight.conjRight.eqTrans
        (mapTwo numberValue eb (mapTwo Lists.drop ek ex)).symmEq)))

def prepend (a : Term n) (ok : Proof Δ (reads r k b x y)) :
    Proof Δ (reads r (.unary .succ k) b (push a x) (push a y)) :=
  .conjIntro (SlotMap.bind a ok.conjLeft) (.conjIntro ok.conjRight.conjLeft
    ((Env.next a y k).eqTrans (ok.conjRight.conjRight.eqTrans
      (mapTwo numberValue (.refl _) (Internal.dropCons k a x).symmEq))))

def zero (r w b : Term n) (reg : Proof Δ (NumberLift.term b)) :
    Proof Δ (reads r .zero b (Env.nums w) (Env.nums (Env.extended true w (value w b)))) :=
  .conjIntro (initialSlots _ _ _) (.conjIntro reg
    ((Env.readMap (Env.extendEq true w _).conjRight _).eqTrans
      ((Env.first _ _).eqTrans (mapTwo numberValue (.refl _) (Internal.dropZero _).symmEq))))

def AgreementAt (op : Program 3) :=
  ∀ {n : Nat} {Δ : List (Formula n)} {f k b y v : Term n},
    Proof Δ (NumberLift.fixed f) → Proof Δ (reads f k b (Env.nums y) (Env.nums v)) →
    Proof Δ (agreement v y f (D op b f k))

end ShiftLink


end ProofTree.Path.Retain.Related.Instantiation
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
