import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackAllSites

set_option autoImplicit false

namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program Arithmetic.Stopping PRLogic PRA
open Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform

/-- The spare driver test is overwritten by the invariant below.
Neither the bound nor the moves inspect it. -/
def replayData : Data := ((actions (.zero 4)).selection.machine.data (.zero 4))

theorem schedule_eq : replayData.schedule = Aux.Replay.Numeric.Source.sourceMoves := rfl

/-- The two PRA deductions for initialization and the successor step. -/
noncomputable def progress : replayData.Progress :=
  (actions (.zero 4)).selection.progress

/-- One quantified PRA proof for all proof codes and all prefix lengths. -/
noncomputable def prefixes : Proof [] replayData.allFrames :=
  replayData.finitePrefixes progress

/-- Exactly one stopping instance is used, at the source schedule. -/
noncomputable def consistency : WithStop (onHistories boardMoves.legal) conZF :=
  .mp (.mp (.pra replayData.eliminate) (.instanceFor replayData.schedule)) (.pra prefixes)

end TimeTravelZF.ZFReduction
