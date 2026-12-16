import TimeTravelZF.TripAgreementProofTreeDepthAfter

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

def OpenCases (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → Cert.Vault.Dynamic.Dispatch.openSite z.tree →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def Running.drawCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R)
    (more : OpenCases Δ x ctx w R) : Remaining Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have ok := valid.2
  cases t
  case commonRoof A B =>
    simp only [Tree.check,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 17 (Encode.join ea eb)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have pathEq (k : Nat) : Builds (test :: Δ) (form (.prec (k+1) 0)) (Multi.path (.numeral k)) :=
      Encode.tag 2 (Encode.join ((numeralEquation Encode.args (k+1)).eqTrans (numeralSum k 1).symmEq) Encode.zero)
    have mark := Encode.tag 9 (Encode.join (Encode.tag 3 Encode.zero)
      (Encode.tag 9 (Encode.join (pathEq A) (pathEq B))))
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 10 mark)))
    exact .impIntro ((active.common hit).resolve resume special)
  case bankExists =>
    simp only [Tree.check,containsAt_iff] at ok
    have shape := Encode.cell 0 (Encode.tag 21 Encode.zero) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 10 (Encode.tag 4 Encode.zero))))
    exact .impIntro ((active.bank hit).resolve resume special)
  all_goals exact more j path lt _ h valid leaf

def Running.withDraws (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : OpenCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R) : Proof Δ R :=
  old.withGraph legacy (old.drawCases resume special more) down resume special

def Running.drawLegal (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))))
    (more : OpenCases Δ x ctx w ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.withDraws legacy more (proceedLegal _ _ _ _) (proceedLegal _ _ _ _) (triggerLegal _ _ _ _)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
