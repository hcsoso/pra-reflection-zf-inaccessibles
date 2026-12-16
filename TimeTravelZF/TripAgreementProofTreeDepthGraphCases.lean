import TimeTravelZF.TripAgreementProofTreeDepthGraph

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

def otherLeaf : Tree → Prop
  | .trans .. | .edge .. | .cover .. | .eqMember .. | .refl .. | .eqContainer .. | .eqCoord .. => False
  | t => Cert.Vault.outstanding t

def Remaining (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → otherLeaf z.tree →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def Running.graphCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R)
    (more : Remaining Δ x ctx w R) : AxiomCases Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have ok := valid.2
  cases t
  case trans A B C =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 10 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 2 (Encode.join ea ec))))
    exact .impIntro ((active.graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send10 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit).resolve resume special)
  case edge A B =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 11 (Encode.join ea eb)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 2 (Encode.join ea eb))))
    exact .impIntro ((active.graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send11 (.numeral A) (.numeral B) ctx w xs) hit).resolve resume special)
  case cover A B =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 12 (Encode.join ea eb)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ea eb))))
    exact .impIntro ((active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send12 (.numeral A) (.numeral B) ctx w xs) hit).resolve resume special)
  case eqMember A B C =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 13 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ea ec))))
    exact .impIntro ((active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send13 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit).resolve resume special)
  case refl A =>
    simp only [Tree.check,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have shape := Encode.cell 0 (Encode.tag 14 ea) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 0 (Encode.join ea ea))))
    exact .impIntro ((active.graph (q := 0) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send14 (.numeral A) ctx w xs) hit).resolve resume special)
  case eqContainer A B C =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 15 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ec ea))))
    exact .impIntro ((active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send15 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit).resolve resume special)
  case eqCoord A B C =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 16 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 0 (Encode.join eb ec))))
    exact .impIntro ((active.graph (q := 0) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send16 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit).resolve resume special)
  all_goals exact more j path lt _ h valid leaf

def Running.withGraph (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : Remaining Δ x ctx w R)
    (down : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R) : Proof Δ R :=
  old.logical legacy (old.graphCases resume special more) down resume special
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
