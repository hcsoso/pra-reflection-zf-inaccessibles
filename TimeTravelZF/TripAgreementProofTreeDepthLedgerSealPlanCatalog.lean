import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryLookup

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
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}


def supplyCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (geom : Proof Δ (Geometry.aligned labels s ctx xs cs))
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    (more : RemainingCases Δ x ctx w R) : FurtherCases Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have hh := PRA.under test joint
  have J := Proof.conjLeft (Proof.conjLeft hh)
  have safe₀ := Joint.guard J
  have geom' := PRA.under test geom
  have ok := valid.2
  cases t
  case bankSupply B t =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have key := Encode.join eb (Encode.ident (num t))
    have shape := Encode.cell 0 (Encode.tag 23 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.1.2 (Encode.tag 4 eb))
    have denied := memberBridge (presentAt same ok.2 (Encode.tag 8 (supplyQuote B t)))
    have safe := Atomic.bank (Inspect.lookup st.data (.conjRight safe₀) hit)
    exact .impIntro (dispatch (active.supply denied safe)
      (supply (b := t) st.data hh hit denied (Geometry.lookupBank st.data geom' hit)) resume special)
  case rowUp X t u =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have key := Encode.join ex (Encode.join (Encode.ident (num t)) (Encode.ident (num u)))
    have shape := Encode.cell 0 (Encode.tag 25 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.1.1.2
      (Encode.tag 5 (Encode.join (Encode.ident (num t)) ex)))
    have denied := memberBridge (presentAt same ok.2 (Encode.tag 8 (supplyQuote X u)))
    have safe := Atomic.row (Inspect.lookup st.data (.conjRight safe₀) hit)
    exact .impIntro (dispatch (active.rowUp denied (Joint.diag J) (.conjRight safe))
      (rowUp (b := t) (c := u) st.data hh hit same ok.1.2 denied
        (Geometry.lookupRow st.data geom' hit)) resume special)
  all_goals exact more j path lt _ h valid leaf

def six (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (geom : Proof Δ (Geometry.aligned labels s ctx xs cs))
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    (more : RemainingCases Δ x ctx w R) : Remaining Δ x ctx w R :=
  drawCases old joint resume special
    (rowCases old joint resume special (supplyCases old joint geom resume special more))


def catalog (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (geom : Proof Δ (Geometry.aligned labels s ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : DeferredCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    (branch : ∀ {F G H : Formula n}, Next (H :: G :: F :: Δ) driver gate p i R)
    (trigger : ∀ {F G H : Formula n}, Handler (H :: G :: F :: Δ) driver gate p i R) : Proof Δ R := by
  have ar := Deep.current old.data (Joint.sound (.conjLeft (.conjLeft joint)))
  exact logical old joint legacy (graphCases old joint resume special
    (six old joint geom resume special (calcCases old joint resume special branch trigger
      (excludeActive ar more)))) down resume special

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
