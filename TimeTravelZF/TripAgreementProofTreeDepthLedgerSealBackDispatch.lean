import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackResume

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}

open Annotation (origin)
open Support.Check.Scope (bodyOf)
open Support.Check.Origin (Side rightHole)
variable {images : Term n}

def localEnv (y q : Term n) := Env.packed .one .zero .zero (pair q (Env.nums y))

def localCaller (call : Proof Δ (Track.caller N p s log f x t r v images h y q)) :
    Proof Δ (Track.caller N p s log f x t r v images h (localEnv y q) (Env.obj (localEnv y q))) := by
  have eq := Env.unpack (Proof.refl (Δ := Δ) (localEnv y q))
  have info := Proof.conjRight call
  have old := Proof.conjRight info
  exact .conjIntro (.conjLeft call) (.conjIntro (.conjLeft info)
    (.conjIntro ((Proof.conjLeft old).eqTrans
      (Cert.Vault.Frozen.codeEq (Proof.conjRight eq).symmEq (.refl _)))
      (ObjectWalk.Reverse.resetRight (.conjLeft eq) (.conjRight old))))

def shiftedMember
    (obj : Proof Δ (.eq (Env.obj y) (push a (push b h))))
    (data : Regular.Evidence Δ labels tape s (plus k a) (plus k b) x) :
    let w := localEnv y (Travel.shift (Env.obj y) k)
    let f := joinCode 1 .zero .one
    Proof Δ (evidenceAt labels tape N p s log w f x (Depth.atom w f x)) := by
  let w := localEnv y (Travel.shift (Env.obj y) k)
  have env := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) w))
  have both := env.eqTrans ((mapTwo shiftSlots obj (.refl _)).eqTrans
    ((shiftCons _ _ _).eqTrans (mapTwo .nodeCode (.refl _) (shiftCons _ _ _))))
  have l := (Env.readMap both .zero).eqTrans (Env.first _ _)
  have rgt := (Env.readMap both .one).eqTrans ((Env.next _ _ .zero).eqTrans (Env.first _ _))
  have entry := Regular.Evidence.build (w := w) N p log (data.move l.symmEq rgt.symmEq)
  exact .conjIntro (.conjLeft entry.proof) (.conjIntro (.conjRight entry.proof)
    (.conjIntro entry.record entry.geometry))

def drawSaved (a k : Term n) (old : Proof Δ (LeftPlan.saved N p s log stack trees)) :
    Proof Δ (LeftPlan.saved N p (output N s a k) log stack trees) :=
  .conjIntro (Track.Batch.Pages.draw _ _ (.conjLeft old)) (Store.draw _ _ (.conjRight old))

def continueRight (old : SpecialReturn Δ driver gate p i g s log stack trees t r arg out)
    (clr : Proof Δ (Clear.archive log))
    (full : Proof Δ (Full.completeAt labels tape ((source driver).budget p) p s log stack trees t r arg out))
    (tag : Proof Δ (SetLog.tag t 4))
    (parts : Proof Δ (SetLog.parts labels ((source driver).budget p) p s log t arg out 4))
    (data : Side Δ ((source driver).budget p) s labels (sourceF r) t r (rightHole (bodyOf (Annotation.frame t))))
    (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p (.unary .succ i) R)
    (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p (.unary .succ i) R) :
    Proof Δ R := by
  let x := Cert.sent (origin t) arg
  have issued := writeRight old tag data full
  have call := localCaller (denial (g := g) data.reply (Proof.conjRight parts))
  have env := LeftPlan.bindingsAt x data.reply.frame old.zero (Proof.conjLeft parts)
  exact resumeWith issued.archives
    (drawSaved _ _ (LeftPlan.moveSaved _ _ _ _ _ _ (LeftPlan.savedAt old.back.data)))
    old.sites old.past clr call
    (shiftedMember (.conjLeft env) (rightMember old tag data full))
    (runRight old tag data full parts) step special

open SetLog (withSets)

/-- Only the collection return remains external to this dispatch. -/
def insertionReturns
    (collect : ∀ {F : Formula n}, Full.PendingSet (F :: Δ) driver p i R 5)
    (step : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver (withSets Regular.Gate.code)
      p (.unary .succ i) R)
    (trigger : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver (withSets Regular.Gate.code)
      p (.unary .succ i) R) :
    Minimum.Reply.SetReturns Δ driver p i R := by
  refine Full.setReturns ?_ collect step trigger
  intro F labels tape g s log stack trees t r arg out back clr full _ tag parts
  exact fun data => continueRight back clr full tag parts data step trigger

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
