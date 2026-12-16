import TimeTravelZF.TripAgreementProofTreeDepthLedgerQuoted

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

def logical (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (axioms : AxiomCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R) : Proof Δ R := by
  refine checked old.code legacy ?_
  rintro j path lt ⟨t,o,m,Γ⟩ h ok
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have key := Proof.conjLeft (branchAssumption (Δ := Δ) test)
  have addr := Proof.conjLeft key
  have bound := Proof.conjRight key
  have st := old.weaken test
  have J := PRA.under test joint
  have same := (Library.Encode.context (Δ := test :: Δ) h).symmEq.eqTrans
    ((ctxMap addr).symmEq.eqTrans (.conjLeft st.code))
  cases t
  case cut A u v => exact .impIntro (cut st J A u v lt h ok.2 bound addr down)
  case keep H u => exact .impIntro (keep st J H u lt h ok.2 bound addr down)
  case unpack A B u => exact .impIntro (unpack st J A B u lt h ok.2 addr bound down)
  case witness A u =>
    have ret := st.quotedObjectWitness A u lt h ok.2 addr bound
    have valid := ok.2
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at valid
    have hit := memberBridge (presentAt same valid.1 (Encode.tag 10 (Encode.ident (form A))))
    exact .impIntro (down ret (openObject g same st.data J hit))
  case witnessN A u =>
    have ret := st.quotedNumberWitness A u lt h ok.2 addr bound
    have valid := ok.2
    simp only [Tree.check,Bool.and_eq_true,containsAt_iff] at valid
    have hit := memberBridge (presentAt same valid.1 (Encode.tag 11 (Encode.ident (form A))))
    exact .impIntro (down ret (openNumber g same st.data J hit))
  case clash A => exact .impIntro (clash st J A h ok.2 addr resume special)
  case split A B u v => exact .impIntro (split st J A B u v h ok addr resume special)
  case instanceAt A b u =>
    exact .impIntro (quotedObjectInstance A b u h ok addr bound st J resume special)
  case instanceN A b u =>
    exact .impIntro (quotedNumberInstance A b u h ok addr st J resume special)
  case doubleNeg => exact False.elim (by simp [Library.Site.Valid,Normal] at ok)
  all_goals exact axioms j path lt _ h ok trivial


def dispatch (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (more : DeferredCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Proceed (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R)
    (branch : ∀ {F G H : Formula n}, Proceed (H :: G :: F :: Δ) driver gate p i R)
    (trigger : ∀ {F G H : Formula n}, Trigger (H :: G :: F :: Δ) driver gate p i R) : Proof Δ R :=
  logical old joint legacy (axiomCases old joint resume special branch trigger more) down resume special

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
