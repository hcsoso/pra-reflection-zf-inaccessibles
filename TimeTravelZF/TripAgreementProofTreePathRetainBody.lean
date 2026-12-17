import TimeTravelZF.TripAgreementProofTreePathRetainSeal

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
namespace Path
open PairRange

namespace Retain

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

namespace Check
open Depth Depth.Ledger Annotation
variable {labels tape bound : Term n}

open Depth.Ledger.Seal
open Library.Encode Source.Quote ObjectWalk Occurrence Library.Partial

def restoreBody (live : Proof Δ (inRange (Env.obj y) b)) (prem : Proof Δ (.eq z (Inst.result f b)))
    (old : Proof Δ (Context.usable N p s log y z x c))
    (safe : Proof Δ (Inspect.ok s c)) (arith : Proof Δ (Deep.ok c))
    (book : Proof Δ (TreeCheck.ok labels s c)) (phys : Proof Δ (Physical.ok s c))
    (stamp : Proof Δ (Seal.Tree.ok labels tape (size tape) s c))
    (geo : Proof Δ (Geometry.ok labels s c)) :
    DynamicRows.Body Δ labels tape N p s log (Env.extended false y (.binary objectAt y b)) f x
      (restoreTree f b y z x (Reframe.run y c)) := by
  have actual := Reframe.exactFrame old
  have dir := startRestore live prem
  have src := Proof.conjLeft old
  exact ⟨rebuildValid dir actual,
    AuxCheck.inspection dir actual (Depth.Rebind.preserve src safe),
    AuxCheck.deep dir actual (Deep.reframe y src arith),
    AuxCheck.preserve (key := labels) ledgerProof dir actual (Depth.Ledger.Rebind.preserve src book),
    AuxCheck.preserve (key := .zero) physicalProof dir actual (ReframeCheck.physical src phys),
    preserveSeal dir actual (ReframeCheck.seals src stamp),
    AuxCheck.preserve (key := labels) geometryProof dir actual (Geometry.rebind src geo)⟩

end Check

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
