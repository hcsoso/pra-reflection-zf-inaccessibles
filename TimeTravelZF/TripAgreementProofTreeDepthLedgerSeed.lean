import TimeTravelZF.TripAgreementProofTreeDepthLedgerLogical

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

def emptyObjects : Proof Δ (.eq (Env.obj Reindex.emptyFrame) .zero) :=
  .conjLeft (Env.unpack (.refl _))

def emptyBoard (s : Term n) : Proof Δ (Store.live s Reindex.emptyFrame) :=
  Cert.Vault.Rows.rewrite emptyObjects.symmEq emptyObjects.symmEq emptyObjects.symmEq
    (Inputs.initial _ _)

def seedEarly (N : Term n) : Proof Δ (Env.live (count (Anchor.initial N)) (Env.obj Reindex.emptyFrame)) := by
  have ds := (mapOne .leftCode (seedBoard (Δ := Δ) N)).eqTrans (pairFields.left _ _)
  have len : Proof Δ (.eq (count (Anchor.initial N)) (.numeral 2)) :=
    (mapOne Lists.size ds).eqTrans ((sizeCons _ _).eqTrans
      (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))))
  have e := mapTwo (paramCourse Env.peakStep) (emptyObjects (Δ := Δ)) (Proof.refl .zero)
  exact replaceBound len.symmEq (mapOne .succ e.symmEq)
    (Env.emptyLive (Raise.numeralLe 1 2 (by decide)))

def beginRun (driver : Program 4) (gate : Program 1) (refuted : Proof Δ (.eq (.unary refuteZF p) .one))
    (width : Proof Δ (WidthScan.valid (Reindex.root p) .zero)) :
    Running Δ driver gate p .zero .zero (Anchor.initial ((source driver).budget p))
      (Reindex.root p) .zero .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero .zero .zero :=
  ⟨Funding.beginRun driver p, Depth.ordinary _ (Replace.refutation p refuted)
    (WidthScan.change (.refl _) ((mapOne Lists.size emptyObjects).eqTrans sizeNil).symmEq width),
    Depth.empty gate,
    originsEmpty, Store.start _ _ _ _,emptyBoard _,seedEarly _⟩

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
