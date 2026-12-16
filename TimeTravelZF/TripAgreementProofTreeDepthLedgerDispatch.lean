import TimeTravelZF.TripAgreementProofTreeDepthLedgerCalcCases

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

variable (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs))
include old joint

def cut (A : F) (u v : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.cut A u v,o,m,Γ⟩)
    (ok : (Tree.cut A u v).check o m Γ = true)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (eq : Proof Δ (.eq x (Library.address (idx,path))))
    (step : Proceed Δ driver gate p i R) : Proof Δ R :=
  step (Running.quotedCut A u v lt h ok bound eq old)
    (Joint.cut joint old.data g (val (form A)) pc (val (Source.Quote.addr u (A :: Γ))))

def keep (H : Ctx) (u : Tree) (lt : idx < 13)
    (h : Reach (startAt idx) path ⟨.keep H u,o,m,Γ⟩)
    (ok : (Tree.keep H u).check o m Γ = true)
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (eq : Proof Δ (.eq x (Library.address (idx,path))))
    (step : Proceed Δ driver gate p i R) : Proof Δ R := by
  have st := Running.quotedKeep H u lt h ok bound eq old
  simp only [Tree.check,Bool.and_eq_true,selectable_iff] at ok
  have e := eq.eqTrans (exactAddress h)
  have same := ((ctxMap e).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have sub := Library.Encode.subset H ok.1 same
  exact step st (Joint.advance (Joint.restrict joint sub) (index s g) .one
    (Store.current (Store.atRestriction old.data sub)))

def afterGraph
    (resume : ∀ {F G : Formula n}, Proceed (G :: F :: Δ) driver gate p i R)
    (special : ∀ {F G : Formula n}, Trigger (G :: F :: Δ) driver gate p i R)
    (branch : ∀ {F G H : Formula n}, Proceed (H :: G :: F :: Δ) driver gate p i R)
    (trigger : ∀ {F G H : Formula n}, Trigger (H :: G :: F :: Δ) driver gate p i R)
    (more : DeferredCases Δ x ctx w R) : Remaining Δ x ctx w R :=
  six old joint resume special (calcCases old joint resume special branch trigger
    (excludeActive (Deep.current old.data (Joint.sound joint)) more))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
