import TimeTravelZF.SplitFrames

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan
open Script.Scan

/-- All five verified rows use this same scan. More alternatives can be
supplied at the end without changing the existing proofs. -/
def logical (extra : Program 3) :=
  rules Stock.sourceStock (eitherP clashRule (eitherP cutRule
    (eitherP unpackRule (eitherP splitRule (eitherP insertedRule extra)))))

def logicalClash (extra : Program 3) : Includes clashRule (logical extra) :=
  .second (.first .here)

def logicalCut (extra : Program 3) : Includes cutRule (logical extra) :=
  .second (.second (.first .here))

def logicalUnpack (extra : Program 3) : Includes unpackRule (logical extra) :=
  .second (.second (.second (.first .here)))

def logicalSplit (extra : Program 3) : Includes splitRule (logical extra) :=
  .second (.second (.second (.second (.first .here))))

def logicalKeep (extra : Program 3) : Includes insertedRule (logical extra) :=
  .second (.second (.second (.second (.second (.first .here)))))

def logicalMore {p extra : Program 3} (h : Includes p extra) : Includes p (logical extra) :=
  .second (.second (.second (.second (.second (.second h)))))

structure Remaining (extra : Program 3) where
  reflexive : Constructor 1 (.zero 3) (normalized (logical extra))
  substitution : Constructor 2 (.zero 3) (normalized (logical extra))
  axiomRow : Constructor 3 (.zero 3) (normalized (logical extra))
  fresh : Constructor 4 (.zero 3) (normalized (logical extra))
  witness : Constructor 7 (.zero 3) (normalized (logical extra))
  instanceRow : Constructor 8 (.zero 3) (normalized (logical extra))

def completeRows {extra : Program 3} (more : Remaining extra) : rows (logical extra) := by
  intro j lt
  match j with
  | 0 => exact normalizedClash (logicalClash extra) _
  | 1 => exact more.reflexive
  | 2 => exact more.substitution
  | 3 => exact more.axiomRow
  | 4 => exact more.fresh
  | 5 => exact normalizedUnpack (logicalUnpack extra) _
  | 6 => exact normalizedSplit (logicalCut extra) (logicalKeep extra) (logicalSplit extra) _
  | 7 => exact more.witness
  | 8 => exact more.instanceRow
  | 9 => exact normalizedDouble (logicalCut extra) (logicalClash extra) _
  | 10 => exact normalizedCut (logicalCut extra) _
  | j+11 => exact False.elim (by omega)

end TreeScan
end TimeTravelZF.Aux.Replay.Numeric.Internal
