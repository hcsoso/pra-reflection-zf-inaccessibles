import TimeTravelZF.TripAgreementProofTreeDepthLedgerSeed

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

open Arithmetic.Program.Batch

def tape (N i z h : Term n) :=
  Formula.conj (good (tapeOf z)) (.conj (Internal.lower (.unary Lists.size (tapeOf z)) i)
    (.conj (.eq h (pastOf (tapeOf z) i)) (.eq (whole N (tapeOf z)) (boardOf z))))

def synced (driver : Program 4) (p i g s c : Term n) :=
  let D := source driver
  Formula.conj (onTape (D.budget p) p i g s c)
    (.conj (tape (D.budget p) i (D.stage p i) (D.past p i)) (D.data.legalAt p i))

def encodeSync (a : Synced Δ driver p i g s c) :
    Proof Δ (synced driver p i g s c) :=
  .conjIntro a.state (.conjIntro (.conjIntro a.tape.valid (.conjIntro a.tape.bound
    (.conjIntro a.tape.past a.tape.board))) a.legal)

def decodeSync (a : Proof Δ (synced driver p i g s c)) :
    Synced Δ driver p i g s c := by
  have b := Proof.conjLeft (Proof.conjRight a)
  have d := Proof.conjRight (Proof.conjRight b)
  exact ⟨.conjLeft a,⟨.conjLeft b,.conjLeft (.conjRight b),.conjLeft d,.conjRight d⟩,
    .conjRight (.conjRight a)⟩

def active (driver : Program 4) (gate : Program 1)
    (p i g s x ctx pc w xs log stack trees ann refs ms cs labels : Term n) :=
  let N := (source driver).budget p
  Formula.conj (synced driver p i g s (Reindex.child x pc w xs))
    (.conj (Placement.part (tableAt p) pc x)
    (.conj (Internal.lower (Birth.amount s) (Funding.cost x))
    (.conj (Internal.lower N (Funding.demand x))
    (.conj (Depth.ready x ctx w)
    (.conj (Depth.sites gate log)
    (.conj (Depth.origins log)
    (.conj (Store.state N p s log stack trees w ctx xs ann refs ms cs)
    (.conj (Store.live s w)
    (.conj (Env.live (count s) (Env.obj w))
      (checks labels N p s log stack trees ctx xs cs))))))))))

def encode (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs)) :
    Proof Δ (active driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs labels) :=
  .conjIntro (encodeSync old.run.site.sync) (.conjIntro old.run.site.here
    (.conjIntro old.run.funds.localBound (.conjIntro old.run.funds.globalBound
    (.conjIntro old.code (.conjIntro old.sites (.conjIntro old.past
    (.conjIntro old.data (.conjIntro old.live (.conjIntro old.early joint)))))))))

variable (a₀ : Proof Δ (active driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs labels))
include a₀

def decode : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs := by
  have h := Proof.conjRight a₀
  have f := Proof.conjRight h
  have b := Proof.conjRight (Proof.conjRight f)
  have d := Proof.conjRight (Proof.conjRight (Proof.conjRight b))
  exact ⟨⟨⟨decodeSync (.conjLeft a₀),.conjLeft h⟩,⟨.conjLeft f,.conjLeft (.conjRight f)⟩⟩,
    .conjLeft b,.conjLeft (.conjRight b),.conjLeft (.conjRight (.conjRight b)),
    .conjLeft d,.conjLeft (.conjRight d),.conjLeft (.conjRight (.conjRight d))⟩

def extract : Proof Δ (checks labels ((source driver).budget p) p s log stack trees ctx xs cs) :=
  .conjRight (.conjRight (.conjRight (.conjRight (.conjRight (.conjRight
    (.conjRight (.conjRight (.conjRight (.conjRight a₀)))))))))

omit a₀ in
def seed (driver : Program 4) (gate : Program 1) (refuted : Proof Δ (.eq (.unary refuteZF p) .one))
    (width : Proof Δ (WidthScan.valid (Reindex.root p) .zero)) :
    Proof Δ (active driver gate p .zero .zero (Anchor.initial ((source driver).budget p))
      (Reindex.root p) .zero .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero .zero .zero
      seedLabels) :=
  encode (beginRun driver gate refuted width) (initial _ _)

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
