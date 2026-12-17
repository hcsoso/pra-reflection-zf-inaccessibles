import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealFullInstances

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


def logical (clr : Proof Δ (Clear.state s log)) (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx) R))
    (axioms : AxiomCases Δ x ctx w R)
    (down : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (resume : ∀ {F G : Formula n}, Next (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Handler (G :: F :: Δ) driver gate p i R) : Proof Δ R := by
  refine checked old.code legacy ?_
  rintro j path lt ⟨t,o,m,Γ⟩ h ok
  let test := Formula.conj (.conj (.eq x (Library.address (j,path)))
    (Internal.lower (size (Env.obj w)) (.numeral o))) (.eq (TreeScan.ctx x) ctx)
  have key := Proof.conjLeft (branchAssumption (Δ := Δ) test)
  have addr := Proof.conjLeft key
  have bound := Proof.conjRight key
  have st := old.weaken test
  have J := PRA.under test joint
  have C := PRA.under test clr
  have H := Proof.conjRight C
  have same := (Library.Encode.context (Δ := test :: Δ) h).symmEq.eqTrans
    ((ctxMap addr).symmEq.eqTrans (.conjLeft st.code))
  cases t
  case cut A u v => exact .impIntro (quotedCut C A u v lt h ok.2 bound addr st J down)
  case keep H u => exact .impIntro (quotedKeep C H u lt h ok.2 bound addr st J down)
  case unpack A B u => exact .impIntro (unpack C st J A B u lt h ok.2 addr bound down)
  case witness A u =>
    have ret := st.quotedObjectWitness A u lt h ok.2 addr bound
    have valid := ok.2
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at valid
    have hit := memberBridge (presentAt same valid.1 (Encode.tag 10 (Encode.ident (form A))))
    exact .impIntro (down ret (Clear.draw _ _ _ C (Funding.enough st.run.funds.localBound))
      (openObject g same st.data J hit))
  case witnessN A u =>
    have ret := st.quotedNumberWitness A u lt h ok.2 addr bound
    have valid := ok.2
    simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at valid
    have hit := memberBridge (presentAt same valid.1 (Encode.tag 11 (Encode.ident (form A))))
    exact .impIntro (down ret (Clear.draw _ _ _ C (Funding.enough st.run.funds.localBound))
      (openNumber g same st.data J hit))
  case clash A => exact .impIntro (clash H st J A h ok.2 addr resume special)
  case split A B u v => exact .impIntro (split H st J A B u v h ok addr resume special)
  case instanceAt A b u =>
    exact .impIntro (quotedObjectInstance H A b u h ok addr bound st J resume special)
  case instanceN A b u =>
    exact .impIntro (quotedNumberInstance H A b u h ok addr st J resume special)
  case doubleNeg => exact False.elim (by simp [Library.Site.Valid,Normal] at ok)
  all_goals exact axioms j path lt _ h ok trivial

end Seal.Full
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
