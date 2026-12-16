import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetNumbers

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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace TriggerDraw
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open SetNumbers (constantAt)

def leftIndependent (k : Term n) (sc : Proof Δ (fitsAt d c)) :
    Proof Δ (constantAt (leftHole c) k) :=
  SetNumbers.bind (SetNumbers.both (SetNumbers.atom 1 (by decide) _ _)
    (SetNumbers.negative (SetNumbers.pure k (insPresentation sc))))

def rightIndependent (k : Term n) (sc : Proof Δ (fitsAt d c)) :
    Proof Δ (constantAt (rightHole c) k) :=
  SetNumbers.bind (SetNumbers.both (SetNumbers.atom 2 (by decide) _ _)
    (SetNumbers.both (SetNumbers.pure k (insPresentation sc))
      (SetNumbers.negative (SetNumbers.atom 1 (by decide) _ _))))

def collectionIndependent (k a : Term n) (sc : Proof Δ (fitsAt d c)) :
    Proof Δ (constantAt (colHole a c) k) := by
  have mat := SetNumbers.pure k (ObjectWalk.Scoped.matrix sc)
  exact SetNumbers.bind (SetNumbers.both (SetNumbers.atom 1 (by decide) _ _)
    (SetNumbers.both (SetNumbers.bind mat) (SetNumbers.negative
      (SetNumbers.bind (SetNumbers.both (SetNumbers.atom 1 (by decide) _ _) mat)))))

variable (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
    (phys : Proof Δ (Physical.state s log trees ctx xs cs))
    (live : Proof Δ (Store.live s w)) (early : Proof Δ (Env.live (count s) (Env.obj w)))
include store joint phys live early

def insertChecked (y : Term n)
    (order : Proof Δ (mem ctx (joinCode 2 i b))) (roof : Proof Δ (mem ctx (tagTerm 3 b)))
    (denied : Proof Δ (mem ctx (neg (insertTarget i b c))))
    (paid : Proof Δ (Internal.lower N (required (insertTarget i b c))))
    (sc : Proof Δ (fitsAt (.unary .succ (size (Env.obj w))) c)) :
    let x := Facts.pt w i
    Proof Δ (returned (insertionTape labels c (Env.obj w)) N p (inserted N s x y)
      (insertLog N s x y log w c) (snoc (snoc stack .zero) .zero) (snoc (snoc trees .zero) .zero)
      ctx ann refs cs (insertTarget i b c) (insertArg (count s) (insertData s w c))
      (insertProof N s y log w i b c)) := by
  have bound := Physical.above store (Physical.State.active phys) (State.active (Joint.book joint)) order roof
  have pos := Proof.conjLeft (completed N y bound).right
  have ready := insertion (Facts.pt w i) y c store joint
  exact insertInvoke store joint phys order roof denied
    (insertCallers _ _ _ _ early live pos (Joint.diag ready) paid sc
      (SetNumbers.agreement (leftIndependent _ sc))
      (SetNumbers.agreement (rightIndependent _ sc)))

def collectChecked (x : Term n)
    (denied : Proof Δ (mem ctx (neg (collectTarget a c))))
    (paid : Proof Δ (Internal.lower N (required (collectTarget a c))))
    (idx : Proof Δ (Inputs.inRange (Env.obj w) a))
    (sc : Proof Δ (fitsAt (.unary .succ (.unary .succ (size (Env.obj w)))) c)) :
    Proof Δ (returned (collectionTape labels) N p (collected N s x)
      (collectLog N s x log w a c) (snoc stack .zero) (snoc trees .zero)
      ctx ann refs cs (collectTarget a c) (collectArg (count s) (collectData s w a c))
      (collectProof N s x log w a c)) := by
  have ready := collection x a c store joint
  exact collectInvoke store joint phys denied (collectionCaller _ _ _ early live (Joint.diag ready)
    paid idx sc (SetNumbers.agreement (collectionIndependent _ _ sc)))

end TriggerDraw
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
