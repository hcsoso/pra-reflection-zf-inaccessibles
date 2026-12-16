import TimeTravelZF.TripAgreementProofTreeDepthCalcCases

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

/-- The only remaining quoted instructions are 18, 19, 20 and 26.
Legacy scanner nodes and special return destinations are separate. -/
def deferredLeaf : Tree → Prop
  | .insertFailures .. | .collection .. | .regular .. | .least .. => True
  | _ => False

theorem classify (t : Tree) :
    pending t → deferredLeaf t ∨ (∃ a e, t = .nonzero a e) := by
  cases t <;> first | exact fun _ => .inl trivial | exact fun h => False.elim h |
    exact fun _ => .inr ⟨_,_,rfl⟩

def DeferredCases (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → deferredLeaf z.tree →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

def excludeNonzero (sound : Proof Δ (Library.Eval.sound w ctx))
    (more : DeferredCases Δ x ctx w R) : PendingCases Δ x ctx w R := by
  rintro j path lt ⟨t,o,m,Γ⟩ h valid leaf
  cases t
  case nonzero a e =>
    let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
    have u := branchAssumption (Δ := Δ) test
    have same := (Library.Encode.context (Δ := test :: Δ) h).symmEq.eqTrans
      ((ctxMap (Proof.conjLeft (Proof.conjLeft u))).symmEq.eqTrans (Proof.conjRight u))
    exact .impIntro (Library.Eval.exclude (Γ := Γ) (PRA.under test sound) same
      (t := a) (e := e) (o := o) (m := m) valid.2)
  all_goals first | exact more j path lt _ h valid trivial | exact False.elim leaf

def Running.arithmeticLegal
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (guard : Proof Δ (Inspect.aligned s ctx xs cs))
    (diag : ∀ {F : Formula n}, Diagonal (F :: Δ) s)
    (sound : Proof Δ (Library.Eval.sound w ctx))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))))
    (more : DeferredCases Δ x ctx w ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.calcLegal guard diag legacy (excludeNonzero sound more)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
