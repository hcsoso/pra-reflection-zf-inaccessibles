import TimeTravelZF.TripAgreementProofTreeDepthInspectContext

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

def afterIndex (i : Nat) :
    Builds Δ (lit (i+1)) (plus (.numeral i) .one) :=
  (numeralEquation Encode.args (i+1)).eqTrans
    ((addSucc (.numeral i) .zero).eqTrans (mapOne .succ (addZero _))).symmEq

def supplyQuote (i : Nat) (t : Num) :
    Builds Δ (form (TimeTravelZF.Aux.supply t i)) (Row.supply (.numeral i) (val (num t))) :=
  Encode.tag 10 (Encode.tag 9 (Encode.join
    (Encode.tag 1 (Encode.join Encode.zero (afterIndex i)))
    (Encode.tag 5 (Encode.join (Encode.ident _) Encode.zero))))

def remaining : Tree → Prop
  | .bankSupply .. | .rowUp .. => False
  | t => further t

def RemainingCases (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → remaining z.tree →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def Running.supplyCases (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (guard : Proof Δ (Inspect.aligned s ctx xs cs))
    (diag : ∀ {F : Formula n}, Diagonal (F :: Δ) s)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R)
    (more : RemainingCases Δ x ctx w R) : FurtherCases Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft (Proof.conjLeft e)).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have st := old.weaken test
  have ok := valid.2
  cases t
  case bankSupply B t =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have eb := numeralEquation (Δ := test :: Δ) Encode.args B
    have key := Encode.join eb (Encode.ident (num t))
    have shape := Encode.cell 0 (Encode.tag 23 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.1.2 (Encode.tag 4 eb))
    have denied := memberBridge (presentAt same ok.2 (Encode.tag 8 (supplyQuote B t)))
    have safe := Atomic.bank (Inspect.lookup st.data (PRA.under _ guard) hit)
    exact .impIntro ((active.supply denied safe).resolve resume special)
  case rowUp X t u =>
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at ok
    have ex := numeralEquation (Δ := test :: Δ) Encode.args X
    have key := Encode.join ex (Encode.join (Encode.ident (num t)) (Encode.ident (num u)))
    have shape := Encode.cell 0 (Encode.tag 25 key) same Encode.zero Encode.zero
    have active := st.change (eq.eqTrans shape)
    have hit := memberBridge (presentAt same ok.1.1.2
      (Encode.tag 5 (Encode.join (Encode.ident (num t)) ex)))
    have denied := memberBridge (presentAt same ok.2 (Encode.tag 8 (supplyQuote X u)))
    have safe := Atomic.row (Inspect.lookup st.data (PRA.under _ guard) hit)
    exact .impIntro ((active.rowUp denied diag (.conjRight safe)).resolve resume special)
  all_goals exact more j path lt _ h valid leaf

def Running.withSupply (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (guard : Proof Δ (Inspect.aligned s ctx xs cs))
    (diag : ∀ {F : Formula n}, Diagonal (F :: Δ) s)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : RemainingCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R) : Proof Δ R :=
  old.withRows legacy (old.supplyCases guard diag resume special more) down resume special

def Running.supplyLegal (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (guard : Proof Δ (Inspect.aligned s ctx xs cs))
    (diag : ∀ {F : Formula n}, Diagonal (F :: Δ) s)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))))
    (more : RemainingCases Δ x ctx w ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.withSupply guard diag legacy more (proceedLegal _ _ _ _) (proceedLegal _ _ _ _) (triggerLegal _ _ _ _)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
