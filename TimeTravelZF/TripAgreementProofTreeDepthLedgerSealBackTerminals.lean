import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackProjection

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

namespace Ordinary
variable (clr : Proof Δ (Clear.archive log))
  (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p i R)
  (special : ∀ {F : Formula n}, Full.Handler (F :: Δ) driver gate p i R)
include clr old check step special

def clash (eq : Proof Δ (.eq x (TreeScan.clashCell f ctx)))
    (hit : Proof Δ (mem ctx f)) (denied : Proof Δ (mem ctx (neg f))) : Proof Δ R := by
  have ret := old.arrive denied (Store.clashStep (.conjLeft old.sites) old.data
    (old.change eq).run.site.sync denied hit)
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  exact Full.dispatch clr ret (Full.applyAt check old.data denied (Context.select (Store.current old.data) hit)
    (Inspect.select (.conjRight (Joint.guard J)) hit)
    (Deep.select (.conjRight (Joint.sound J)) hit)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight (.conjLeft check)))) hit)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight check))) hit)) step special


def split (eq : Proof Δ (.eq x (TreeScan.terminal f h ctx)))
    (left : Proof Δ (mem ctx f)) (right : Proof Δ (mem ctx h))
    (denied : Proof Δ (mem ctx (neg (joinCode 9 f h)))) : Proof Δ R := by
  have ret := old.arrive denied (Store.splitStep (.conjLeft old.sites) old.data
    (old.change eq).run.site.sync left right denied)
  have l := Store.lookup old.data left
  have r := Store.lookup old.data right
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  have I := Proof.conjRight (Joint.guard J)
  have D := Proof.conjRight (Joint.sound J)
  have L := Ledger.State.active (Joint.book J)
  have P := Physical.State.active (Proof.conjLeft (Proof.conjRight base))
  have S := Seal.State.active (Proof.conjLeft (Proof.conjRight (Proof.conjLeft check)))
  have H := Geometry.State.active (.conjRight (Proof.conjRight check))
  refine Full.dispatch clr ret (Full.applyAt check old.data denied (Reframe.join .zero l r) ?_ ?_ ?_ ?_ ?_ ?_) step special
  · exact Inspect.combine
      (Depth.Rebind.preserve (.conjLeft l) (Inspect.select I left))
      (Depth.Rebind.preserve (.conjLeft r) (Inspect.select I right))
  · exact Deep.combine
      (Deep.reframe w (.conjLeft l) (Deep.select D left))
      (Deep.reframe w (.conjLeft r) (Deep.select D right))
  · exact TreeCheck.combine
      (Ledger.Rebind.preserve (.conjLeft l) (TreeCheck.select L left))
      (Ledger.Rebind.preserve (.conjLeft r) (TreeCheck.select L right))
  · exact Physical.combine
      (ReframeCheck.physical (.conjLeft l) (Physical.select P left))
      (ReframeCheck.physical (.conjLeft r) (Physical.select P right))
  · exact Tree.combine
      (ReframeCheck.seals (.conjLeft l) (Tree.select S left))
      (ReframeCheck.seals (.conjLeft r) (Tree.select S right))
  · exact Geometry.combine
      (Geometry.rebind (.conjLeft l) (Geometry.select H left))
      (Geometry.rebind (.conjLeft r) (Geometry.select H right))


end Ordinary

namespace Ordinary
variable (clr : Proof Δ (Clear.archive log))
  (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (step : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver gate p i R)
  (special : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver gate p i R)
include clr old check step special

def applyClash : Proof Δ (.imp (enabled clashRule Replace.scanner x ctx) R) := by
  let F := enabled clashRule Replace.scanner x ctx
  have info := clashElim (branchAssumption (Δ := Δ) F)
  have hits := Proof.conjRight info
  exact .impIntro (clash (PRA.under F clr) (old.weaken F) (PRA.under F check) step special
    (.conjLeft info) (memberBridge (.conjLeft hits)) (memberBridge (.conjRight hits)))

def applySplit : Proof Δ (.imp (enabled splitRule Replace.scanner x ctx) R) := by
  let F := enabled splitRule Replace.scanner x ctx
  have info := terminalElim (branchAssumption (Δ := Δ) F)
  have hits := Proof.conjRight info
  have rest := Proof.conjRight hits
  exact .impIntro (split (PRA.under F clr) (old.weaken F) (PRA.under F check) step special
    (.conjLeft info) (memberBridge (.conjLeft hits)) (memberBridge (.conjLeft rest))
    (memberBridge (.conjRight rest)))

end Ordinary

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
