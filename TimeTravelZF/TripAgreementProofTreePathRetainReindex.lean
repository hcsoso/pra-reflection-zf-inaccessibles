import TimeTravelZF.TripAgreementProofTreePathRetainRows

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

open Depth Depth.Ledger Depth.Ledger.Seal
namespace Rows
variable {ctx xs cs labels tape : Term n}

def moves (labels tape N p s log y a ctx xs cs : Term n) :
    DynamicRows.Moves Δ program (arg y a ctx xs cs) labels tape N p s log y a ctx xs cs where
  rows := by
    intro P j _ old
    exact row a old
  inspect := by
    intro P j _ old chk
    have e := equation (Δ := P :: Δ) j y a ctx xs cs
    exact (mapTwo (paramCourse Inspect.step) e (.refl _)).eqTrans
      (AuxCheck.inspection (startLift _ y a) (Reframe.exactFrame old)
        (Depth.Rebind.preserve (.conjLeft old) chk))
  deep := by
    intro P j _ old chk
    have e := equation (Δ := P :: Δ) j y a ctx xs cs
    exact (mapTwo (paramCourse Deep.step) e (.refl _)).eqTrans
      (AuxCheck.deep (startLift _ y a) (Reframe.exactFrame old)
        (Deep.reframe y (.conjLeft old) chk))
  ledger := by
    intro P j _ old chk
    have e := equation (Δ := P :: Δ) j y a ctx xs cs
    exact (mapTwo (paramCourse TreeCheck.step) e (.refl _)).eqTrans
      (AuxCheck.preserve (key := labels) Check.ledgerProof (startLift _ y a) (Reframe.exactFrame old)
        (Depth.Ledger.Rebind.preserve (.conjLeft old) chk))
  physical := by
    intro P j _ old chk
    have e := equation (Δ := P :: Δ) j y a ctx xs cs
    exact (mapTwo (paramCourse Physical.step) e (.refl _)).eqTrans
      (AuxCheck.preserve (key := .zero) Check.physicalProof (startLift _ y a) (Reframe.exactFrame old)
        (ReframeCheck.physical (.conjLeft old) chk))
  sealedRows := by
    intro P j _ old chk
    have e := equation (Δ := P :: Δ) j y a ctx xs cs
    exact (mapTwo (paramCourse Seal.Tree.step) e (.refl _)).eqTrans
      (Check.preserveSeal (startLift _ y a) (Reframe.exactFrame old)
        (ReframeCheck.seals (.conjLeft old) chk))
  geometry := by
    intro P j _ old chk
    have e := equation (Δ := P :: Δ) j y a ctx xs cs
    exact (mapTwo (paramCourse Geometry.step) e (.refl _)).eqTrans
      (AuxCheck.preserve (key := labels) Check.geometryProof (startLift _ y a) (Reframe.exactFrame old)
        (Geometry.rebind (.conjLeft old) chk))
end Rows

/-- Both operations are now available in every object-language arity.
The same cell program serves each independently requested side check. -/
def operations (n : Nat) : DynamicRows.Reindexing n where
  lift := by
    intro Γ labels tape N p s log w a ctx xs cs
    exact ⟨Rows.program,Rows.arg w a ctx xs cs,Rows.moves labels tape N p s log w a ctx xs cs⟩
  restore := by
    intro Γ labels tape N p s log w f b z x c live eq use safe deep book phys paid geo
    exact ⟨restoreTree f b w z x (Reframe.run w c),
      Check.restoreBody live eq use safe deep book phys paid geo⟩

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
