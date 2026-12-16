import TimeTravelZF.TripAgreementProofTreeDepthLedgerContinue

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

def drawCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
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
  have hh := PRA.under test joint
  have safe₀ := Joint.guard hh
  have ar := Joint.sound hh
  have bk := Joint.book hh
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
    exact .impIntro (resolve (active.common hit) (common st.data safe₀ ar bk g hit) resume special)
  case bankExists =>
    simp only [Tree.check,containsAt_iff] at ok
    have shape := Encode.cell 0 (Encode.tag 21 Encode.zero) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok (Encode.tag 8 (Encode.tag 10 (Encode.tag 4 Encode.zero))))
    exact .impIntro (resolve (active.bank hit) (newBank st.data safe₀ ar bk g hit) resume special)
  all_goals exact more j path lt _ h valid leaf

def rowCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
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
  have hh := PRA.under test joint
  have safe₀ := Joint.guard hh
  have ar := Joint.sound hh
  have bk := Joint.book hh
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
    have top := memberBridge (presentAt same ok.1.1 (Encode.tag 4 eb))
    have mem₁ := memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join ex eb)))
    exact .impIntro (resolve (active.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inl rfl))
      (Row.send22 (.numeral B) (.numeral X) ctx w xs) hit (Row.bankValid _))
      (bankMember st.data safe₀ ar bk top mem₁ hit) resume special)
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
    have top := memberBridge (presentAt same ok.1.1.2 (Encode.tag 5 (Encode.join (Encode.ident (num t)) ex)))
    have mem₁ := memberBridge (presentAt same ok.1.2 (Encode.tag 1 (Encode.join ey ex)))
    exact .impIntro (resolve (active.direct (Row.dispatch _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl rfl)))
      (Row.send24 (.numeral X) (.numeral Y) (val (num t)) ctx w xs) hit
      (Row.downValid _))
      (rowDown (c := t) st.data safe₀ ar bk top mem₁ hit) resume special)
  all_goals exact more j path lt _ h valid leaf
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
