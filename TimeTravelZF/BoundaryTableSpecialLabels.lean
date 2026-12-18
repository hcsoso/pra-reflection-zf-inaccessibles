import TimeTravelZF.BoundaryTableSpecialBounds
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

open Support.Check.Origin (leftHole rightHole)
open Travel (size)

def padLabels (labels : Term n) : Nat → Term n
  | 0 => labels
  | j+1 => Travel.snoc (padLabels labels j) .zero

def padKeep (d : Nat) (hit : Proof Δ (Travel.slot log i x)) :
    Proof Δ (Travel.slot (padLabels log d) i x) := by
  induction d with
  | zero => exact hit
  | succ j ih => exact Travel.Birth.keep .zero ih

def labelsAfter (log w c : Term n) :=
  padLabels (Travel.snoc log (Support.Check.Origin.label c (Env.obj w))) 6

def labelAt (w c : Term n) (sync : Proof Δ (.eq (size log) h)) :
    Proof Δ (Travel.slot (labelsAfter log w c) h (Support.Check.Origin.label c (Env.obj w))) := by
  let item := Support.Check.Origin.label c (Env.obj w)
  exact padKeep 6 ((mapTwo Lists.lookup (.refl (Travel.snoc log item)) sync.symmEq).eqTrans
    (Travel.Birth.last log item))

def checks (N log w v c h : Term n) :=
  let labels := labelsAfter log w c
  Formula.conj (Support.Check.Origin.check N labels (leftHole c) .zero
    (triggerFrame 3 w v c h) .zero .zero .zero .zero)
    (Support.Check.Origin.check N labels (rightHole c) .zero
      (triggerFrame 4 w v c h) .zero .zero .zero .zero)

def checkTriggers (w v : Term n) (sync : Proof Δ (.eq (size log) h))
    (left : Proof Δ (Internal.lower N (required (leftHole c))))
    (right : Proof Δ (Internal.lower N (required (rightHole c))))
    (charge : Proof Δ (Internal.lower N (Support.Check.Origin.charge c))) :
    Proof Δ (checks N log w v c h) := by
  have hit := labelAt w c sync
  exact .conjIntro (Support.Check.Origin.admit w v 3 (Support.Check.Origin.leftFact left charge hit))
    (Support.Check.Origin.admit w v 4 (Support.Check.Origin.rightFact right charge hit))
end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
