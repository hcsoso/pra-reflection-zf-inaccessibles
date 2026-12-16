import TimeTravelZF.TripAgreementProofTreePathLedgerInduction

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
namespace LedgerCopy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
open Depth.Ledger
variable {key H out labels : Term n}

open Track.Batch (noteAt refAt)
def nextBoard (call : Proof Δ (Track.caller N p s log f q t r v m g y (Env.obj y)))
    (board : Proof Δ (Depth.Color.Checked.state s)) :
    Proof Δ (Depth.Color.Checked.state (Mixed.boardFor s t)) := by
  have ticket := Proof.conjLeft (Proof.conjLeft call)
  have live := Proof.conjRight (Proof.conjRight (Proof.conjRight ticket))
  exact Depth.Color.Checked.resume (Denials.useLive live) board

/-- The same physical application that supplies a valid proof tree also
preserves the recursive ledger test. The receiver's ticket supplies
the guards for the destination board. -/
def applyChecked (receiver : Proof Δ (valid N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (valid N p s log y g x c))
    (board : Proof Δ (Depth.Color.Checked.state s)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    let dst := Mixed.boardFor s (noteAt (pointer b))
    Proof Δ (.conj (Depth.Color.Checked.state dst) (TreeCheck.ok labels dst (.binary Copy.applyCode b c))) := by
  have call := denial receiver
  have next := nextBoard call board
  have h := receive argument call board (Depth.Color.Checked.coherentAt next) ok
  exact .conjIntro next ((mapTwo (paramCourse TreeCheck.step) (Copy.applyEq b argument) (.refl _)).eqTrans h)

def applyAll (receiver : Proof Δ (valid N p s log y (tagTerm 8 g) q b))
    (argument : Proof Δ (valid N p s log y g x c))
    (board : Proof Δ (Depth.Color.Checked.state s))
    (inspect : Proof Δ (Depth.Inspect.ok s c)) (deep : Proof Δ (Depth.Deep.ok c))
    (ok : Proof Δ (TreeCheck.ok labels s c)) :
    let z := pointer b
    let t := noteAt z
    let dst := Mixed.boardFor s t
    let out := Term.binary Copy.applyCode b c
    Proof Δ (.conj (valid N p dst log (Annotation.frame t) (sourceF (refAt z)) (sent (origin t) x) out)
      (.conj (Depth.Inspect.ok dst out) (.conj (Depth.Deep.ok out)
        (.conj (Depth.Color.Checked.state dst) (TreeCheck.ok labels dst out))))) := by
  have h := Depth.Deep.receive argument (denial receiver) deep
  exact .conjIntro (Copy.applyValid receiver argument)
    (.conjIntro (Copy.applyInspected receiver argument inspect)
      (.conjIntro ((mapTwo (paramCourse Depth.Deep.step) (Copy.applyEq b argument) (.refl _)).eqTrans h)
        (applyChecked receiver argument board ok)))
end LedgerCopy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
