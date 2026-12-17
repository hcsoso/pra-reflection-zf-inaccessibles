import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealLeastDispatch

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

namespace Minimum.Build
open Seal
variable {tape : Term n}

def quoted (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver (SetLog.withSets Regular.Gate.code) p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (Full.active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (down : ∀ {F : Formula n}, Full.Next (F :: Δ) driver (SetLog.withSets Regular.Gate.code) p i R)
    (resume : ∀ {F G : Formula n}, Full.Next (G :: F :: Δ) driver (SetLog.withSets Regular.Gate.code) p i R)
    (special : ∀ {F G : Formula n}, Full.Handler (G :: F :: Δ) driver (SetLog.withSets Regular.Gate.code) p i R)
    (branch : ∀ {F G H : Formula n}, Full.Next (H :: G :: F :: Δ) driver (SetLog.withSets Regular.Gate.code) p i R)
    (trigger : ∀ {F G H : Formula n}, Full.Handler (H :: G :: F :: Δ) driver (SetLog.withSets Regular.Gate.code) p i R) : Proof Δ R :=
by
  refine Regular.withRegularity clr old joint legacy ?_ down resume special branch trigger
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  cases t
  case least A t =>
    let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
    have e := branchAssumption (Δ := Δ) test
    have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
    have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
    have ok := valid.2
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have fit : F.Fits o (m+1) A := of_decide_eq_true ok.1.1.1
    have le : (Minimum.lowerBody A).obj ≤ o :=
      Nat.le_trans (Nat.le_of_eq (Least.dimensions A).1) fit.1
    have width := extendBound (Proof.conjRight (Proof.conjLeft e)) (Raise.numeralLe _ _ le)
    have present := Encode.ident (Δ := test :: Δ) (form (A.instN t))
    have absent := Encode.tag (Δ := test :: Δ) 8 (Minimum.goalEq A)
    have args := Encode.join (Encode.join (Encode.ident (form A)) (Encode.ident (num t)))
      (Encode.join present absent)
    have shape := Encode.cell 0 (Encode.tag 26 args) same Encode.zero Encode.zero
    have active := (old.weaken test).change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.1.2 present)
    have denied := memberBridge (presentAt same ok.2 absent)
    exact .impIntro (dispatchLeast A t
      (Minimum.Gate.acceptsAll (SetLog.choose Regular.Gate.code) A (Minimum.Gate.contains lt h))
      active (PRA.under test (.conjRight clr)) (PRA.under test joint)
      width denied hit resume special)
  all_goals contradiction

end Minimum.Build
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
