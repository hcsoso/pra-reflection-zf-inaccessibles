import TimeTravelZF.TripAgreementProofTreePathCopyApply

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
namespace Context
open Cert (sent)
open Cert.Vault.Special
open Track.Batch (noteAt refAt images)
open Annotation (origin)
variable {ctx xs cs : Term n}

/-- The header records the exact frame used when validating the proof.
A branch may change its program counter while preserving both bindings. -/
def owner (c : Term n) := fst (details c)
def equalEnv (y w : Term n) :=
  Formula.conj (.eq (Env.obj y) (Env.obj w)) (.eq (Env.nums y) (Env.nums w))
def usable (N p s log y f x c : Term n) :=
  Formula.conj (valid N p s log (owner c) f x c) (equalEnv y (owner c))

def ownerEq (ok : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (.eq (owner c) y) := by
  have hdr := (mapOne .leftCode (mapOne .pred (Proof.conjLeft ok))).eqTrans (headEq _ _)
  exact Annotation.head (Annotation.tail (Annotation.tail hdr))

def useExact (ok : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (usable N p s log y f x c) := by
  have e := (ownerEq ok).symmEq
  have b := mapOne bindings e
  exact .conjIntro (ProofTree.relabel e (.refl _) (.refl _) ok)
    (.conjIntro (mapOne .leftCode b) (mapOne .rightCode b))

def changeEnv (eq : Proof Δ (equalEnv w y)) (old : Proof Δ (usable N p s log y f x c)) :
    Proof Δ (usable N p s log w f x c) :=
  .conjIntro (.conjLeft old) (.conjIntro
    ((Proof.conjLeft eq).eqTrans (.conjLeft (.conjRight old)))
    ((Proof.conjRight eq).eqTrans (.conjRight (.conjRight old))))

def branchEnv (pc y : Term n) : Proof Δ (equalEnv (Exit.branch pc y) y) :=
  .conjIntro (Track.Batch.branchObjects pc y) (Cert.Vault.Frozen.branchNumbers pc y)

def callerEnv (eq : Proof Δ (equalEnv w y))
    (old : Proof Δ (Track.caller N p s log f x t r v m g y (Env.obj y))) :
    Proof Δ (Track.caller N p s log f x t r v m g w (Env.obj w)) := by
  have B := Proof.conjRight old
  have C := Proof.conjRight B
  have V := Proof.conjRight C
  have e := Proof.conjLeft eq
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft B)
    (.conjIntro ((Proof.conjLeft C).eqTrans
      (Cert.Vault.Frozen.codeEq (Proof.conjRight eq).symmEq (.refl _)))
      (.conjIntro (ObjectWalk.Pass.bindings (.refl _) e (.conjLeft V))
        (ObjectWalk.Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) e (.refl .one))
          (.conjRight V)))))

def call (old : Proof Δ (usable N p s log y (tagTerm 8 g) x b)) :
    let z := pointer b
    let t := noteAt z
    let r := refAt z
    Proof Δ (Track.caller N p s log (sourceF r) x t r (Annotation.frame t)
      (images z) g y (Env.obj y)) :=
  callerEnv (.conjRight old) (denial (.conjLeft old))

def resume (t : Term n) := Exit.branch (Annotation.counter t) (Annotation.frame t)

def applyAt (receiver : Proof Δ (usable N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (usable N p s log y g x c)) :
    let z := pointer b
    let t := noteAt z
    Proof Δ (usable N p (Mixed.boardFor s t) log (resume t) (sourceF (refAt z))
      (sent (origin t) x) (.binary Path.Copy.applyCode b c)) := by
  have eq := Proof.conjRight argument
  have D := callerEnv (w := owner c) (.conjIntro (Proof.conjLeft eq).symmEq
    (Proof.conjRight eq).symmEq) (call receiver)
  have data := Proof.conjLeft argument
  exact changeEnv (branchEnv _ _) (useExact (Path.changeCert (Path.Copy.applyEq b data)
    (Path.Copy.receive data D)))
end Context
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
