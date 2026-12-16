import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumResolve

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

/-- These are the three other deferred instructions. -/
def setLeaf : Tree → Prop
  | .insertFailures .. | .collection .. | .regular .. => True
  | _ => False

def SetCases (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → setLeaf z.tree →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def minimumCases (old : Running Δ driver (funded gate) p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (accept : ∀ j path, j < 13 → ∀ (o m : Nat) (Γ : Ctx) (A : F) (t : Num),
      Reach (startAt j) path ⟨.least A t,o,m,Γ⟩ → Minimum.Build.Accepts gate A)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver (funded gate) p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver (funded gate) p i R)
    (more : SetCases Δ x ctx w R) : DeferredCases Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  cases t <;> try exact more j path lt _ h valid leaf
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
    exact .impIntro (Minimum.Build.dispatchMinimum A t (accept j path lt o m Γ A t h)
      active (PRA.under test joint)
      width denied hit resume special)
  all_goals contradiction

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
