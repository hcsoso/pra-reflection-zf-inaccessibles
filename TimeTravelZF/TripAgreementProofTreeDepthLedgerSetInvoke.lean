import TimeTravelZF.TripAgreementProofTreeDepthLedgerSetArguments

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
open Support (clock)
open Support.Check.Origin (leftHole rightHole colHole insertionTape collectionTape)
open Cert (sent)

def returned (labels N p s log stack trees ctx ann refs cs f x c : Term n) :=
  let t := pick ctx ann (neg f)
  let r := pick ctx refs (neg f)
  let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
  Formula.conj (Minimum.invoked labels N p s log stack trees ctx ann refs cs f x c)
    (Physical.state (Mixed.boardFor s t) log trees
      (push (sourceF r) (Links.context r)) (push (sent (origin t) x) (Annotation.deps t))
      (push out (Env.get trees (Links.number r))))

def invoke (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
    (phys : Proof Δ (Physical.state s log trees ctx xs cs))
    (denied : Proof Δ (mem ctx (neg f))) (eq : Proof Δ (.eq f g))
    (arg : Proof Δ (verified labels N p s log w g x c)) :
    Proof Δ (returned labels N p s log stack trees ctx ann refs cs f x c) := by
  have prior := Proof.conjLeft arg
  have data := ProofTree.relabel (.refl _) eq.symmEq (.refl _) (Proof.conjLeft prior)
  exact .conjIntro (Minimum.invokeChecked store joint denied (.conjIntro data (.conjRight prior)))
    (Physical.State.invoke phys store (.conjLeft (Joint.guard joint)) (State.boards (Joint.book joint))
      denied (Context.useExact data) (.conjRight arg))

def leftFrame (s w c : Term n) := frameAt w (count s) (clock s) c 3 1
def rightFrame (s w c : Term n) := frameAt w (count s) (clock s) c 4 1
def collectionFrame (s w a c : Term n) := frameAt w (count s) (clock s) (pair a c) 5 5
def firstLog (N s x y log w c : Term n) :=
  Mixed.after N (post N s x .zero) y log (leftHole c) (leftFrame s w c)
def insertLog (N s x y log w c : Term n) :=
  Mixed.after N (post N (post N s x .zero) y .zero) y (firstLog N s x y log w c)
    (rightHole c) (rightFrame s w c)
def collectLog (N s x log w a c : Term n) :=
  Mixed.after N (output N s x (.numeral 4)) x log (colHole a c) (collectionFrame s w a c)

def caller (N p s log f x t r fr v : Term n) :=
  Track.caller N p s log f x t r fr (Env.obj fr) f v (Env.obj v)

def leftNote (N s x y w c : Term n) :=
  Mixed.note N (post N s x .zero) y (leftFrame s w c)
def rightNote (N s x y w c : Term n) :=
  Mixed.note N (post N (post N s x .zero) y .zero) y (rightFrame s w c)
def collectNote (N s x w a c : Term n) :=
  Mixed.note N (output N s x (.numeral 4)) x (collectionFrame s w a c)

def insertCalls (N p s x y log w c : Term n) :=
  let dst := inserted N s x y
  let book := insertLog N s x y log w c
  let first := firstLog N s x y log w c
  Formula.conj (caller N p dst book (leftHole c) (leftRecord s w c)
      (leftNote N s x y w c) (Mixed.pointer log (leftHole c)) (leftFrame s w c) (insertFrame s w))
    (caller N p dst book (rightHole c) (rightRecord s w c)
      (rightNote N s x y w c) (Mixed.pointer first (rightHole c)) (rightFrame s w c) (insertFrame s w))

def collectCall (N p s x log w a c : Term n) :=
  caller N p (collected N s x) (collectLog N s x log w a c) (colHole a c) (collectData s w a c)
    (collectNote N s x w a c) (Mixed.pointer log (colHole a c)) (collectionFrame s w a c) (collectFrame s w)

def insertProof (N s y log w i b c : Term n) :=
  let x := Facts.pt w i
  let first := firstLog N s x y log w c
  insertTree s w i b c
    (packet (leftNote N s x y w c) (Mixed.pointer log (leftHole c)) (Env.obj (leftFrame s w c)))
    (packet (rightNote N s x y w c) (Mixed.pointer first (rightHole c)) (Env.obj (rightFrame s w c)))

def collectProof (N s x log w a c : Term n) :=
  collectTree s w a c (packet (collectNote N s x w a c) (Mixed.pointer log (colHole a c))
    (Env.obj (collectionFrame s w a c)))

variable (store : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
    (phys : Proof Δ (Physical.state s log trees ctx xs cs))
include store joint phys

def insertInvoke (order : Proof Δ (mem ctx (joinCode 2 i b))) (roof : Proof Δ (mem ctx (tagTerm 3 b)))
    (denied : Proof Δ (mem ctx (neg (insertTarget i b c))))
    (calls : Proof Δ (insertCalls N p s (Facts.pt w i) y log w c)) :
    let x := Facts.pt w i
    Proof Δ (returned (insertionTape labels c (Env.obj w)) N p (inserted N s x y)
      (insertLog N s x y log w c) (snoc (snoc stack .zero) .zero) (snoc (snoc trees .zero) .zero)
      ctx ann refs cs (insertTarget i b c) (insertArg (count s) (insertData s w c))
      (insertProof N s y log w i b c)) := by
  have bound := Physical.above store (Physical.State.active phys) (State.active (Joint.book joint)) order roof
  have ready := insertion (Facts.pt w i) y c store joint
  exact invoke (Store.atInsertion _ _ _ store) ready (Physical.State.insertion _ _ _ store joint phys)
    denied (Support.Check.Origin.insertKey i b c)
    (insertVerified _ bound (Joint.diag ready) (.conjLeft calls) (.conjRight calls))

def collectInvoke (denied : Proof Δ (mem ctx (neg (collectTarget a c))))
    (call : Proof Δ (collectCall N p s x log w a c)) :
    Proof Δ (returned (collectionTape labels) N p (collected N s x)
      (collectLog N s x log w a c) (snoc stack .zero) (snoc trees .zero)
      ctx ann refs cs (collectTarget a c) (collectArg (count s) (collectData s w a c))
      (collectProof N s x log w a c)) := by
  have ready := collection x a c store joint
  exact invoke (Store.atCollection _ _ _ store) ready (Physical.State.collection _ _ _ store joint phys)
    denied (Support.Check.Origin.collectionKey a c) (collectVerified _ (Joint.diag ready) call)

end TriggerDraw
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
