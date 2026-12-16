import TimeTravelZF.TripAgreementProofTreeStoreReplay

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

open Exit (neg selected)
open Inputs (pick)
open Cert (sent)
open Annotation (keyData markData markDot keyDot)
open Reindex Lowering Placement Funding
variable {gate : Program 1} {driver : Program 4}

def liveEmpty (s : Term n) (empty : Proof Δ (.eq (Env.obj y) .zero)) :
    Proof Δ (live s y) :=
  Cert.Vault.Rows.rewrite empty.symmEq empty.symmEq empty.symmEq (Inputs.initial _ _)

def liveDraw (N a k : Term n) (old : Proof Δ (live s y)) :
    Proof Δ (live (output N s a k) y) := by
  refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
  let x := Env.obj y
  let idx := Inputs.witness (Inputs.inspect (Rows.test false)) (size x)
    (bundle (Rows.positions (output N s a k) .zero .zero .zero) x x x)
  exact Rows.encode (ObjectWalk.Joint.drawEdge N a k (Rows.recovered
    (PRA.under (inRange x idx) old) assumeEq))

def liveNumber (a : Term n) (old : Proof Δ (live s y)) :
    Proof Δ (live s (Env.extended true y a)) := by
  have e := (Proof.conjLeft (Env.extendEq (Δ := Δ) true y a)).symmEq
  exact Cert.Vault.Rows.rewrite e e e old

def liveObject (old : Proof Δ (live s y)) (edge : Proof Δ (agrees s a a)) :
    Proof Δ (live s (Env.extended false y a)) := by
  have e := (Proof.conjLeft (Env.extendEq (Δ := Δ) false y a)).symmEq
  exact Cert.Vault.Rows.rewrite e e e (Inputs.extend old (Rows.encode edge))

def sizeObject (a : Term n) (bound : Proof Δ (Internal.lower (size (Env.obj y)) k)) :
    Proof Δ (Internal.lower (size (Env.obj (Env.extended false y a))) (.unary .succ k)) :=
  replaceBound ((mapOne Lists.size (Proof.conjLeft (Env.extendEq false y a))).eqTrans
    (sizeCons _ _)).symmEq (.refl _) (incBound bound)

def sizeNumber (a : Term n) (bound : Proof Δ (Internal.lower (size (Env.obj y)) k)) :
    Proof Δ (Internal.lower (size (Env.obj (Env.extended true y a))) k) :=
  replaceBound (mapOne Lists.size (Proof.conjLeft (Env.extendEq true y a)).symmEq) (.refl _) bound
end Store
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
