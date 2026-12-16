import TimeTravelZF.TripAgreementProofTreeDepthRowEmit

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

def further : Tree → Prop
  | .bankMember .. | .rowDown .. => False
  | t => Cert.Vault.Dynamic.Dispatch.openSite t

def FurtherCases (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → further z.tree →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def Running.rowCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R)
    (more : FurtherCases Δ x ctx w R) : OpenCases Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have ok := valid.2
  cases t
  case bankMember B X =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have shape := Encode.cell 0 (Encode.tag 22 (Encode.join eb ex)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have row := Encode.tag 5 (Encode.join (Encode.tag 0 Encode.zero) ex)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 11 row)))
    exact .impIntro ((active.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inl rfl))
      (Row.send22 (.numeral B) (.numeral X) ctx w xs) hit (Row.bankValid _)).resolve resume special)
  case rowDown X Y t =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have ey := numeralEquation (Δ := test :: Δ) Encode.args Y
    have key := Encode.join ex (Encode.join ey (Encode.ident (num t)))
    have shape := Encode.cell 0 (Encode.tag 24 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have zero := Encode.tag (Δ := test :: Δ) 0 Encode.zero
    have row := Encode.tag 5 (Encode.join zero ey)
    have less := Encode.tag 7 (Encode.join zero (Shift.quoted t).symmEq)
    have body := Encode.tag 9 (Encode.join less row)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 11 body)))
    exact .impIntro ((active.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)))
      (Row.send24 (.numeral X) (.numeral Y) (val (num t)) ctx w xs) hit
      (Row.downValid _)).resolve resume special)
  all_goals exact more j path lt _ h valid leaf

def Running.withRows (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : FurtherCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R) : Proof Δ R :=
  old.withDraws legacy (old.rowCases resume special more) down resume special

def Running.rowLegal (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))))
    (more : FurtherCases Δ x ctx w ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.withRows legacy more (proceedLegal _ _ _ _) (proceedLegal _ _ _ _) (triggerLegal _ _ _ _)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
