import TimeTravelZF.TripAgreementProofTreeDepthCases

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

def AxiomCases (Δ : List (Formula n)) (x ctx w : Term n) (R : Formula n) :=
  ∀ (j : Nat) (path : List Bool), j < 13 → ∀ z : Library.Site,
    Reach (startAt j) path z → z.Valid → Cert.Vault.outstanding z.tree →
    Proof Δ (.imp (.conj (.conj (.eq x (Library.address (j,path)))
      (Internal.lower (size (Env.obj w)) (.numeral z.objs))) (.eq (TreeScan.ctx x) ctx)) R)

/-- Discharge the logical instructions of the checked catalogue. Each
conclusion is an object-language proof under the original assumptions.
The source scanner and the nonlogical leaves have separate obligations. -/
def Running.logical (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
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
  cases t
  case cut A u v => exact .impIntro (down (st.quotedCut A u v lt h ok.2 bound addr))
  case keep H u => exact .impIntro (down (st.quotedKeep H u lt h ok.2 bound addr))
  case unpack A B u => exact .impIntro (down (st.quotedUnpack A B u lt h ok.2 addr bound))
  case witness A u => exact .impIntro (down (st.quotedObjectWitness A u lt h ok.2 addr bound))
  case witnessN A u => exact .impIntro (down (st.quotedNumberWitness A u lt h ok.2 addr bound))
  case clash A => exact .impIntro ((st.quotedClash A h ok.2 addr).resolve resume special)
  case split A B u v => exact .impIntro ((st.quotedSplit A B u v h ok addr).resolve resume special)
  case instanceAt A b u =>
    exact .impIntro ((st.quotedObjectInstance A b u h ok addr bound).resolve resume special)
  case instanceN A b u =>
    exact .impIntro ((st.quotedNumberInstance A b u h ok addr).resolve resume special)
  case doubleNeg => exact False.elim (by simp [Library.Site.Valid,Normal] at ok)
  all_goals exact axioms j path lt _ h ok trivial

def Running.logicalLegal (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (legacy : Proof Δ (.imp (provesAt Replace.scanner x ctx)
      ((source driver).data.legalAt p (.unary .succ i))))
    (axioms : AxiomCases Δ x ctx w ((source driver).data.legalAt p (.unary .succ i))) :
    Proof Δ ((source driver).data.legalAt p (.unary .succ i)) :=
  old.logical legacy axioms (proceedLegal _ _ _ _) (proceedLegal _ _ _ _) (triggerLegal _ _ _ _)
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
