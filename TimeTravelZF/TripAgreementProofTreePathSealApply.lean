import TimeTravelZF.TripAgreementProofTreePathSealInduction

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
namespace Path
open PairRange
namespace SealCopy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
open Depth.Ledger
variable {key H out labels : Term n}

open Track.Batch (noteAt refAt)

variable {tape bound : Term n}
def bundleAt (labels tape bound : Term n) := pair labels (pair tape bound)

def paramsEq (labels tape bound s : Term n) :
    let cfg := bundleAt labels tape bound
    Proof Δ (.eq (pair (pair (fst cfg) (fst (snd cfg))) (pair (snd (snd cfg)) s))
      (pair (pair labels tape) (pair bound s))) := by
  have e : Proof Δ (.eq (snd (bundleAt labels tape bound)) (pair tape bound)) := pairFields.right _ _
  exact mapTwo .pairCode (mapTwo .pairCode (pairFields.left _ _) (Annotation.head e))
    (mapTwo .pairCode (Annotation.tail e) (.refl _))

def receiveAt (data : Proof Δ (valid N p s log y g x c))
    (call : Proof Δ (Track.caller N p s log f q t r v m g y (Env.obj y)))
    (board : Proof Δ (Depth.Color.Checked.state s))
    (facts : Proof Δ (TreeCheck.ok labels s c)) (sealedOk : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound (Mixed.boardFor s t)
      (Copy.rebuildAt t v f x c (Env.obj v) m y g)) := by
  have prior : Proof Δ (sourceOk (bundleAt labels tape bound) s c) :=
    .conjIntro ((mapTwo (paramCourse TreeCheck.step) (.refl c)
      (mapTwo .pairCode (pairFields.left _ _) (.refl _))).eqTrans facts)
      ((mapTwo (paramCourse Seal.Tree.step) (.refl c) (paramsEq _ _ _ _)).eqTrans sealedOk)
  have next := LedgerCopy.nextBoard call board
  exact (mapTwo (paramCourse Seal.Tree.step) (.refl _) (paramsEq _ _ _ _).symmEq).eqTrans
    (receive data call board (Depth.Color.Checked.coherentAt next) prior)

/-- Both callers may use a tree whose owner agrees with their frame. -/
def applyAt (receiver : Proof Δ (Context.usable N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (Context.usable N p s log y g x c)) (board : Proof Δ (Depth.Color.Checked.state s))
    (facts : Proof Δ (TreeCheck.ok labels s c)) (sealedOk : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound (Mixed.boardFor s (noteAt (pointer b)))
      (.binary Copy.applyCode b c)) := by
  have eq := Proof.conjRight argument
  have D := Context.callerEnv (w := Context.owner c) (.conjIntro (Proof.conjLeft eq).symmEq
    (Proof.conjRight eq).symmEq) (Context.call receiver)
  have data := Proof.conjLeft argument
  exact (mapTwo (paramCourse Seal.Tree.step) (Copy.applyEq b data) (.refl _)).eqTrans
    (receiveAt data D board facts sealedOk)

def applyAll (receiver : Proof Δ (valid N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (valid N p s log y g x c))
    (board : Proof Δ (Depth.Color.Checked.state s))
    (facts : Proof Δ (TreeCheck.ok labels s c)) (checked : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    let t := noteAt (pointer b)
    let dst := Mixed.boardFor s t
    let out := Term.binary Copy.applyCode b c
    Proof Δ (.conj (Depth.Color.Checked.state dst)
      (.conj (TreeCheck.ok labels dst out) (Seal.Tree.ok labels tape bound dst out))) := by
  have prev := LedgerCopy.applyChecked receiver argument board facts
  have h := receiveAt argument (denial receiver) board facts checked
  exact .conjIntro (.conjLeft prev) (.conjIntro (.conjRight prev)
    ((mapTwo (paramCourse Seal.Tree.step) (Copy.applyEq b argument) (.refl _)).eqTrans h))

end SealCopy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
