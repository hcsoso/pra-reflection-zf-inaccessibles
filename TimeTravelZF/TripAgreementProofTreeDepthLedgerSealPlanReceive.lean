import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanRetarget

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
namespace Seal.LeftPlan
open Support.Check (rep)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (insMatrix leftHole Side)
open Annotation (origin)
variable {arg out tape bound e : Term n}

open Cert (sent)

variable {m : Term n}

def receive (call : Proof Δ (Track.caller N p s log f b t r w m h y (Env.obj y)))
    (archive : Proof Δ (pages labels tape N p s log))
    (lt : Proof Δ (Internal.lower (size tape) (.unary .succ k)))
    (arg : Proof Δ (TriggerDraw.verified labels N p s log y h x c))
    (sealedOk : Proof Δ (Tree.ok labels tape k s c)) :
    Proof Δ (Body.holds labels tape (size tape) N p (Mixed.boardFor s t) log w f
      (sent (origin t) x) (Path.Copy.rebuildAt t w f x c (Env.obj w) m y h)) := by
  have data := Proof.conjLeft (Proof.conjLeft arg)
  have info := Proof.conjRight (Proof.conjLeft arg)
  have facts := Proof.conjRight (Proof.conjRight info)
  have board := Pages.board archive
  have now := Stay.current (Proof.conjLeft archive) board
  have le := extendBound lt (fitOfGap ((addSucc k .zero).eqTrans (mapOne .succ (addZero _))))
  have full : Proof Δ (Tree.ok labels tape (size tape) s c) :=
    Keep.preserve (fun h => h) (fun h => h) ⟨fun h => h⟩ (fun h => h)
      data (.conjIntro now (.conjIntro le sealedOk)) facts
  have rebuilt := Path.Copy.receiveCertified data call
  have dstBoard := Path.LedgerCopy.nextBoard call board
  exact Body.store (.conjIntro (.conjIntro (.conjLeft rebuilt)
    (.conjIntro (.impElim (.conjRight rebuilt) (.conjLeft info))
      (.conjIntro (Deep.receive data call (.conjLeft (.conjRight info)))
        (Path.LedgerCopy.receive data call board (Color.Checked.coherentAt dstBoard) facts))))
    (Path.PhysicalCopy.receive data call board (.conjRight arg)))
    (Path.SealCopy.receiveAt data call board facts full)

def rebuilt (N s t tape x out : Term n) :=
  let u := Mixed.boardFor s t
  let e := sealOf x
  let a := note N s t tape x out
  let z := dataOf out
  let y := Records.savedTree u tape e
  let w := Annotation.frame a
  Path.Copy.rebuildAt a w (sourceF (refAt z)) (Records.savedArg e) y (Env.obj w)
    (shift (Track.Batch.images z) (len u e)) (Context.owner y) (Records.savedFormula u tape e)

def receiveLeft (D : Side Δ N s labels f t r (leftHole (bodyOf (Annotation.frame t))))
    (zero : Proof Δ (.eq (Annotation.left t) .zero)) (tag : Proof Δ (SetLog.tag t 3))
    (archive : Proof Δ (pages labels tape N p (Mixed.boardFor s t) log))
    (guard : Proof Δ (check (Mixed.boardFor s t) tape (size tape) (lhs (sent (origin t) arg))
      (rep (Annotation.frame t)) (sealOf (sent (origin t) arg))))
    (parts : Proof Δ (SetLog.parts labels N p s log t arg out 3)) :
    let x := sent (origin t) arg
    let a := note N s t tape x out
    let z := dataOf out
    Proof Δ (Body.holds labels tape (size tape) N p (Mixed.boardFor (dst N s t tape x) a)
      log (Annotation.frame a) (sourceF (refAt z))
      (sent (origin a) (Records.savedArg (sealOf x))) (rebuilt N s t tape x out)) := by
  have call := frozenCaller D zero tag archive guard parts
  have data := argument D zero tag archive guard parts
  have recd := Pages.records archive
  have tick := Records.lookup recd guard
  have board := Proof.conjRight (Match.legal D recd (Pages.boundTo archive) (Pages.board archive) guard)
  have mid := Pages.trip archive (Proof.conjLeft (Proof.conjRight tick)) board
  exact receive call mid (.conjLeft tick) (.conjLeft data) (.conjLeft (.conjRight data))

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
