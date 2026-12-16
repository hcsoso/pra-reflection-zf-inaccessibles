import TimeTravelZF.TripAgreementProofTreeObjectSteps

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Store
open Context (checks)
open Cert.Vault.Special
open Annotation (origin counter)
open Track.Batch
variable {ctx xs cs stack trees ms ann refs pc orig : Term n}

open Exit (neg)
open Inputs (pick)
open Cert (sent)
open Annotation (keyData markData markDot)
open Reindex Lowering Placement Funding

def live (s y : Term n) := Rows.done s (Env.obj y) (Env.obj y) (Env.obj y)

def destinationObjects (l pc w : Term n) : Proof Δ (.eq (Env.obj (dest l pc w)) (Env.obj w)) := by
  refine casesOf (P := .eq l .zero) (Q := nonzeroTerm l) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have eq : Proof (.eq l .zero :: Δ) (.eq (dest l pc w) w) :=
      (mapThree .ifZero assumeEq (.refl _) (.refl _)).eqTrans (zeroBranch _ _)
    exact mapOne .leftCode (mapOne bindings eq)
  · have eq := destLive (Δ := nonzeroTerm l :: Δ) pc w (branchAssumption _)
    exact (mapOne .leftCode (mapOne bindings eq)).eqTrans (branchObjects _ _)

def destinationEnv (t : Term n) :
    Proof Δ (Context.equalEnv (Mixed.frameFor t) (Context.resume t)) :=
  .conjIntro ((destinationObjects _ _ _).eqTrans (branchObjects _ _).symmEq)
    ((numbers _ _ _).eqTrans (Cert.Vault.Frozen.branchNumbers _ _).symmEq)

def reframe (eq : Proof Δ (Context.equalEnv w y))
    (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs)) :
    Proof Δ (state N p s log stack trees w ctx xs ann refs ms cs) := by
  have pages := Proof.conjLeft old
  have active := Context.reframe eq (current old)
  have link := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  exact .conjIntro (.conjIntro (.conjLeft pages)
    (.conjIntro (ObjectLift.activeRows active link) (.conjRight (.conjRight pages))))
    (.conjIntro (.conjLeft (.conjRight old)) (.conjIntro active link))

def liveReturn (old : Proof Δ (ObjectWalk.Mixed.ready s t (Env.obj (Annotation.frame t))
    (Env.obj (Annotation.frame t)) m)) :
    Proof Δ (live (Mixed.boardFor s t) (Mixed.frameFor t)) := by
  have e := (destinationObjects (Δ := Δ) (Annotation.left t) (counter t) (Annotation.frame t)).symmEq
  refine Cert.Vault.Rows.rewrite e e e (Inputs.build (.refl _) (.refl _) (.impIntro ?_))
  let x := Env.obj (Annotation.frame t)
  let b := Mixed.boardFor s t
  let idx := Inputs.witness (Inputs.inspect (Rows.test false)) (size x)
    (bundle (Rows.positions b .zero .zero .zero) x x x)
  have row := Rows.read (Proof.conjLeft (Proof.conjLeft (PRA.under (inRange x idx) old))) assumeEq
  have bound := oldBound s (Proof.conjLeft (Proof.conjRight (Proof.conjRight row)))
  have edge := Grid.resultRefl (keyData t) (markData t) (Annotation.pivot t) (origin t) (markDot t) bound
  have fit := replaceBound (countTrip s (keyData t) (markData t) (Annotation.page t)
    (Annotation.pivot t) (origin t) (markDot t)).symmEq (.refl _) bound
  exact Rows.encode (.conjIntro fit (.conjIntro fit (.conjIntro edge edge)))

def selectedLive (old : Proof Δ (state N p s log stack trees y ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f))) :
    let t := pick ctx ann (neg f)
    Proof Δ (live (Mixed.boardFor s t) (Mixed.frameFor t)) := by
  have caller := Track.fromPending (selectedCall (Proof.conjRight (Proof.conjLeft old)) denied)
  exact liveReturn (Track.read (Proof.conjLeft caller)).rows
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
