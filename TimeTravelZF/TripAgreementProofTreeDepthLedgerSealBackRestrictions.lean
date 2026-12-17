import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackHandlers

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
variable (clr : Proof Δ (Clear.state s log))
  (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
  (check : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
  (step : ∀ {F : Formula n}, Full.Next (F :: Δ) driver gate p i R)
  (width : Proof Δ (WidthScan.valid x (size (Env.obj w))))
include clr old check step width

def applyKeep (d : Nat) : Proof Δ (.imp (enabled (Keep.rule d) Replace.scanner x ctx) R) := by
  let F := enabled (Keep.rule d) Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have parts := Keep.elim en
  have state := (old.weaken F).change (Proof.conjLeft parts)
  have inc := subsetBridge d (Proof.conjLeft (Proof.conjRight parts))
  exact .impIntro (Full.keep (PRA.under F clr) state (PRA.under F check) inc
    (Depth.ordinary w (.conjRight (.conjRight parts))
      (WidthScan.keepPart (WidthScan.change (.conjLeft parts) (.refl _)
        (PRA.under F width)))) step)

def applySingle : Proof Δ (.imp (enabled Single.rule Replace.scanner x ctx) R) := by
  let F := enabled Single.rule Replace.scanner x ctx
  have en := branchAssumption (Δ := Δ) F
  have details := Single.elim en
  have state := (old.weaken F).change (Proof.conjLeft details)
  have sub := subCons (memberBridge (Proof.conjLeft (Proof.conjRight details))) (subNil ctx)
  exact .impIntro (Full.keep (PRA.under F clr) state (PRA.under F check) sub
    (Depth.ordinary w (.conjRight (.conjRight details))
      (WidthScan.keepPart (WidthScan.change (.conjLeft details) (.refl _)
        (PRA.under F width)))) step)

def applyFreshKeep : Proof Δ (.imp (enabled Fresh.keepRule Replace.scanner x ctx) R) := by
  let F := enabled Fresh.keepRule Replace.scanner x ctx
  let h := argument x
  have en := branchAssumption (Δ := Δ) F
  have details := Fresh.keepElim en
  have eq := Proof.conjLeft (Proof.conjRight details)
  have cellEq : Proof (F :: Δ) (.eq x (unaryCell 1 h ctx (lhs x))) :=
    (Proof.conjLeft details).eqTrans (mapTwo .nodeCode
      (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (tagTerm 1 h)) eq.symmEq))
      (.refl (pair (lhs x) .zero)))
  have diag : Proof (F :: Δ) (Travel.sub h h) :=
    .conjLeft (diagonalLaw.prove diagonalRules h .zero .zero)
  have inclusion := (mapTwo Lists.included (.refl h) eq).eqTrans
    (Travel.weaken Fresh.bank (Travel.weaken Fresh.banks diag))
  have state := (old.weaken F).change cellEq
  exact .impIntro (Full.keep (PRA.under F clr) state (PRA.under F check) inclusion
    (Depth.ordinary w (.conjRight (.conjRight details))
      (WidthScan.keepPart (WidthScan.change cellEq (.refl _)
        (PRA.under F width)))) step)

def applyInserted : Proof Δ (.imp (enabled insertedRule Replace.scanner x ctx) R) := by
  let F := enabled insertedRule Replace.scanner x ctx
  have details := insertedElim (branchAssumption (Δ := Δ) F)
  have state := (old.weaken F).change (Proof.conjLeft (Proof.conjRight details))
  let t := tl (tl ctx)
  have diag : Proof (F :: Δ) (Travel.sub t t) :=
    .conjLeft (diagonalLaw.prove diagonalRules t .zero .zero)
  have inclusion : Proof (F :: Δ) (Travel.sub (withoutSecond ctx) ctx) :=
    (mapTwo Lists.included (.refl _) (Proof.conjLeft details)).eqTrans
      (subCons (memHead _ _) (Travel.weaken (hd ctx) (Travel.weaken (hd (tl ctx)) diag)))
  exact .impIntro (Full.keep (PRA.under F clr) state (PRA.under F check) inclusion
    (Depth.ordinary w (.conjRight (.conjRight details))
      (WidthScan.keepPart (WidthScan.change (.conjLeft (.conjRight details)) (.refl _)
        (PRA.under F width)))) step)


end Ordinary

end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
