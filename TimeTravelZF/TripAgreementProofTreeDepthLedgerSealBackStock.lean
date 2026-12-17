import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackSetLeaves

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


/-- Arithmetic stock entries retain their checked calculation, even when the
scanner gives us no path into the catalogue. Only the context is needed. -/
def stockCases (clr : Proof Δ (Clear.archive log)) (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R)
    : Links.ArithmeticCases Δ x ctx R := by
  rintro ⟨t,Γ⟩ _ valid
  let test := Formula.conj (.eq x (.binary (Source.Quote.addr t Γ) .zero .zero))
    (.eq ctx (Stock.ctxAt ⟨t,Γ⟩ .zero .zero))
  have e := branchAssumption (Δ := Δ) test
  have eq := Proof.conjLeft e
  have same : Builds (test :: Δ) (Encode.env Γ) ctx := (Proof.conjRight e).symmEq
  have st := old.weaken test
  have hh := PRA.under test joint
  have ar := Joint.sound (.conjLeft (.conjLeft (.conjLeft hh)))
  have ok := valid.2 0 0
  cases t
  case calculate a b cert _ =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have key := Encode.join (Encode.ident (Δ := test :: Δ) (num a)) (Encode.ident (num b))
    have shape := Encode.cell 0 (Encode.tag 27 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 6 key)))
    exact .impIntro (dispatch (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send27 _ _ _ _ _) hit (Calc.plain (by decide)))
      (numericAtom st.data hh (.inl rfl) hit
        (Deep.calculate (a := a) (b := b) (e := cert) st.data ar same ok.1 hit)) resume special)
  case rowEq a b X cert _ =>
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have tail := Encode.join (Encode.ident (num b)) ex
    have shape := Encode.cell 0 (Encode.tag 29 (Encode.join (Encode.ident (num a)) tail))
      same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.2 (Encode.tag 8 (Encode.tag 5 tail)))
    exact .impIntro (dispatch (PRA.under _ clr) (active.direct (Calc.dispatch _ _ _ _ _ _ _ _ _ (by decide))
      (Calc.send29 _ _ _ _ _ _) hit (Calc.plain (by decide)))
      (rowEq (a := a) (b := b) (e := cert) st.data hh same ok.1.2
        (memberBridge (presentAt same ok.1.1 (Encode.tag 5 (Encode.join (Encode.ident (num a)) ex)))) hit) resume special)
  case nonzero a cert _ =>
    exact .impIntro (Deep.impossible (a := a) (e := cert) (o := 0) (m := 0)
      st.data ar same ok)
  all_goals exact False.elim (Bool.noConfusion valid.1)

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
