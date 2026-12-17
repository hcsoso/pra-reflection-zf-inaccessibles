import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackRestrictions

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

def project (old : Running Δ driver gate p i g s (unaryCell 3 d ctx l) ctx pc w xs log stack trees ann refs ms cs)
    (width : Proof Δ (WidthScan.valid l (size (Env.obj w))))
    (hit : Proof Δ (mem ctx (tagTerm 9 d)))
    (child : Proof Δ (provesAt Replace.scanner l (push (fst d) (push (snd d) ctx)))) :
    let c := pick ctx cs (tagTerm 9 d)
    let a := pointer (lhs c)
    let b := pointer (rhs c)
    Running Δ driver gate p (.unary .succ i) (moveList g s) (Reindex.board ((source driver).budget p) g s)
      l (push (fst d) (push (snd d) ctx)) pc w
      (Links.projected ctx xs d) log stack trees
      (push (noteAt a) (push (noteAt b) ann)) (push (refAt a) (push (refAt b) refs))
      (push a (push b ms)) (push (lhs c) (push (rhs c) cs)) := by
  exact ⟨Links.physical old.run, Depth.ordinary w child width, old.sites, old.past,
    Store.atUnpack g old.data hit, Store.liveDraw _ (Anchor.index s g) .one old.live,
    outputBase _ (Anchor.index s g) .one old.early⟩

def unpack (clr : Proof Δ (Clear.state s log))
    (old : Running Δ driver gate p i g s (unaryCell 3 d ctx l) ctx pc w xs log stack trees ann refs ms cs)
    (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (width : Proof Δ (WidthScan.valid l (size (Env.obj w))))
    (hit : Proof Δ (mem ctx (tagTerm 9 d)))
    (child : Proof Δ (provesAt Replace.scanner l (push (fst d) (push (snd d) ctx))))
    (step : Full.Next Δ driver gate p i R) : Proof Δ R := by
  have st := project old width hit child
  have tree := Store.lookup old.data hit
  have kids := Proof.conjRight (ProofTree.split (Proof.conjLeft tree))
  have env := Proof.conjRight tree
  have rows := Context.add (Context.add (Store.current old.data)
    (Context.changeEnv env (Context.useExact (.conjRight kids))))
    (Context.changeEnv env (Context.useExact (.conjLeft kids)))
  have base := Proof.conjLeft (Proof.conjLeft check)
  have J := Proof.conjLeft base
  have I := Inspect.split (Proof.conjLeft tree) (Inspect.select (.conjRight (Joint.guard J)) hit)
  have D := Deep.split (Proof.conjLeft tree) (Deep.select (.conjRight (Joint.sound J)) hit)
  have L := TreeCheck.split (Proof.conjLeft tree)
    (TreeCheck.select (Ledger.State.active (Joint.book J)) hit)
  have P := Physical.split (Proof.conjLeft tree)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight base))) hit)
  have S := Tree.split (Proof.conjLeft tree)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight (.conjLeft check)))) hit)
  have H := Geometry.split (Proof.conjLeft tree)
    (Geometry.select (Geometry.State.active (.conjRight (.conjRight check))) hit)
  exact step st (Clear.draw _ _ _ clr (Funding.enough old.run.funds.localBound))
    (Full.draw (Anchor.index s g) .zero
    (Full.add (Full.add check (.conjRight I) (.conjRight D) (.conjRight L) (.conjRight P) (.conjRight S) (.conjRight H))
      (.conjLeft I) (.conjLeft D) (.conjLeft L) (.conjLeft P) (.conjLeft S) (.conjLeft H)) rows)


end Ordinary

namespace Ordinary
variable (clr : Proof Δ (Clear.state s log))
  (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p i R)
include clr old check step

def applyUnpack (width : Proof Δ (WidthScan.valid x (size (Env.obj w)))) : Proof Δ (.imp (enabled unpackRule Replace.scanner x ctx) R) := by
  let F := enabled unpackRule Replace.scanner x ctx
  have info := unpackElim (branchAssumption (Δ := Δ) F)
  have st := (old.weaken F).change (Proof.conjLeft info)
  have out := Proof.conjRight info
  exact .impIntro (unpack (PRA.under F clr) st (PRA.under F check)
    (WidthScan.unpackPart (WidthScan.change (.conjLeft info) (.refl _) (PRA.under F width)))
    (memberBridge (.conjLeft out)) (.conjRight out) step)

end Ordinary

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
