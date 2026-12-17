import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullGraph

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

namespace Seal.Full
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}


def graphCases (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    (more : Remaining Δ x ctx w R) : AxiomCases Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have hh := PRA.under test joint
  have P := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft hh)))
  have good := Physical.State.active P
  have ok := valid.2
  cases t
  case trans A B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 10 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 2 (Encode.join ea ec))))
    exact .impIntro (dispatch (PRA.under _ clr) (active.graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send10 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit)
      (pathReturn st.data hh (Physical.trans st.data good (Physical.State.board P)
        (memberBridge (presentAt same ok.1.1 (Encode.tag 2 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.2 (Encode.tag 2 (Encode.join eb ec))))) hit) resume special)
  case edge A B =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 11 (Encode.join ea eb)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 2 (Encode.join ea eb))))
    exact .impIntro (dispatch (PRA.under _ clr) (active.graph (q := 2) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send11 (.numeral A) (.numeral B) ctx w xs) hit)
      (pathReturn st.data hh (Physical.edge st.data good
        (memberBridge (presentAt same ok.1 (Encode.tag 1 (Encode.join ea eb))))) hit) resume special)
  case cover A B =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have shape := Encode.cell 0 (Encode.tag 12 (Encode.join ea eb)) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ea eb))))
    exact .impIntro (dispatch (PRA.under _ clr) (active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send12 (.numeral A) (.numeral B) ctx w xs) hit)
      (cover st.data hh (memberBridge (presentAt same ok.1.2 (Encode.tag 2 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.1 (Encode.tag 3 eb))) hit) resume special)
  case eqMember A B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 13 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ea ec))))
    exact .impIntro (dispatch (PRA.under _ clr) (active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send13 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit)
      (eqMember st.data hh
        (memberBridge (presentAt same ok.1.1 (Encode.tag 0 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join eb ec)))) hit) resume special)
  case refl A =>
    simp only [Aux.Tree.check,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have shape := Encode.cell 0 (Encode.tag 14 ea) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 0 (Encode.join ea ea))))
    exact .impIntro (dispatch (PRA.under _ clr) (active.graph (q := 0) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send14 (.numeral A) ctx w xs) hit)
      (reflexive st.data hh hit) resume special)
  case eqContainer A B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 15 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 1 (Encode.join ec ea))))
    exact .impIntro (dispatch (PRA.under _ clr) (active.graph (q := 1) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send15 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit)
      (eqContainer st.data hh
        (memberBridge (presentAt same ok.1.1 (Encode.tag 0 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join ec eb)))) hit) resume special)
  case eqCoord A B C =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ea := numeralEquation (Δ := test :: Δ) Encode.args A
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have ec := numeralEquation (Δ := test :: Δ) Encode.args C
    have shape := Encode.cell 0 (Encode.tag 16 (Encode.join ea (Encode.join eb ec))) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 0 (Encode.join eb ec))))
    exact .impIntro (dispatch (PRA.under _ clr) (active.graph (q := 0) (by decide) (by decide) (by decide)
      (Cert.Vault.Dynamic.Dispatch.send16 (.numeral A) (.numeral B) (.numeral C) ctx w xs) hit)
      (eqCoord st.data hh
        (memberBridge (presentAt same ok.1.1 (Encode.tag 0 (Encode.join ea eb))))
        (memberBridge (presentAt same ok.1.2 (Encode.tag 0 (Encode.join ea ec)))) hit) resume special)
  all_goals exact more j path lt _ h valid leaf


def catalog (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : DeferredCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    (branch : ∀ {F G H : Formula n}, Next (H :: G :: F :: Δ) driver gate p i R)
    (trigger : ∀ {F G H : Formula n}, Handler (H :: G :: F :: Δ) driver gate p i R) : Proof Δ R := by
  have ar := Deep.current old.data (Joint.sound (.conjLeft (.conjLeft (.conjLeft joint))))
  have saved := Proof.conjRight clr
  exact logical clr old joint legacy (graphCases saved old joint resume special
    (six saved old joint resume special (calcCases saved old joint resume special branch trigger
      (excludeActive ar more)))) down resume special

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
