import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryTransfer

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

namespace Seal.Geometry

def receive (old : Proof Δ (Color.Checked.state s)) (dst : Proof Δ (Color.coherent (Mixed.boardFor s t)))
    (r : Proof Δ (ObjectWalk.Nested.route s t h (Env.obj v) q (Env.obj w) f g))
    (e : Proof Δ (.eq (.binary sendCode x (width (Annotation.page t))) y))
    (facts : Proof Δ (Facts.entry labels s w g x)) (safe : Proof Δ (Atomic.safe s g x)) (ok : Proof Δ (entry labels s w g x)) :
    Proof Δ (entry labels (Mixed.boardFor s t) v f y) := by
  have head := Proof.conjLeft (ObjectWalk.expose (Proof.conjLeft (Proof.conjRight r)))
  have phys : Proof Δ (Floyd.physical (Mixed.boardFor s t)) := Floyd.tripPhysical _ _ _ _ _ _ _
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) .one
    have prev := (PRA.under P head.symmEq).eqTrans assumeEq
    have mem₀ := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight facts))) prev
    have pts := Facts.routePair (idx := 1) (by decide) (PRA.under P old) (PRA.under P r) assumeEq
    have shifted := paste (Annotation.keyData t) (Annotation.markData t) (Annotation.page t)
      (Annotation.pivot t) (Annotation.origin t) (Annotation.markDot t) mem₀
      (.impElim (PRA.under P (.conjLeft ok)) prev)
    exact memberTransfer (PRA.under P dst) (PRA.under P phys) (Physical.flip (.conjLeft pts))
      (Physical.flip (.conjRight pts)) (PRA.under P e) shifted
  · let P := Formula.eq (hd f) (.numeral 4)
    have prev := (PRA.under P head.symmEq).eqTrans assumeEq
    have bank₀ := Proof.impElim (PRA.under P (.conjLeft (.conjRight (.conjRight safe)))) prev
    have pt := Facts.routeSingle (idx := 4) (by decide) (by decide) (PRA.under P old) (PRA.under P r) assumeEq
    have shifted := TraceOrder.pasteBank (Annotation.keyData t) (Annotation.markData t) (Annotation.page t)
      (Annotation.pivot t) (Annotation.origin t) (Annotation.markDot t) bank₀
      (.impElim (PRA.under P (.conjLeft (.conjRight ok))) prev)
    exact bankTransfer (PRA.under P phys) (Physical.flip pt) (PRA.under P e) shifted
  · let P := Formula.eq (hd f) (.numeral 5)
    have prev := (PRA.under P head.symmEq).eqTrans assumeEq
    have top := Proof.impElim (PRA.under P (.conjRight (.conjRight (.conjRight (.conjRight facts))))) prev
    have pt := Facts.routeRow (PRA.under P old) (PRA.under P r) assumeEq
    have shifted := TraceOrder.paste (Annotation.keyData t) (Annotation.markData t) (Annotation.page t)
      (Annotation.pivot t) (Annotation.origin t) (Annotation.markDot t) (.conjLeft top)
      (.impElim (PRA.under P (.conjRight (.conjRight ok))) prev)
    exact rowTransfer (PRA.under P phys) (Physical.flip pt) (PRA.under P e) shifted

end Seal.Geometry
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
