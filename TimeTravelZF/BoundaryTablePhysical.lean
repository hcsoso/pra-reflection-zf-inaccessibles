import TimeTravelZF.BoundaryTableKeep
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Direct
open ByTable (checks)

def pay (old : Proof Δ (checks N q (snapshot k p b) log w ctx xs cs)) :
    Proof Δ (checks N q (Preserve.paid k p b) log w ctx xs cs) := by
  refine ByTable.keep ?_ ?_ ?_ old
  · rw [Preserve.riseSnapshot,Preserve.risePaid]
    exact Preserve.debitLink _ _ _ _
  all_goals simp only [Preserve.riseSnapshot,Preserve.risePaid]; exact Preserve.debitDirected _ _ _

def birth (M c i f e : Term n) (old : Proof Δ (checks N q (snapshot k p b) log w ctx xs cs)) :
    Proof Δ (checks N q (Preserve.current k M p b c i f e) log w ctx xs cs) := by
  refine ByTable.keep ?_ ?_ ?_ old
  · rw [Preserve.riseSnapshot,Preserve.riseCurrent]
    exact Preserve.keepLive _ _ _ _ _ _ _ _ _
  all_goals simp only [Preserve.riseSnapshot,Preserve.riseCurrent]; exact Preserve.directed _ _ _ _ _ _ _ _

def move (e : Proof Δ (.eq t s)) (old : Proof Δ (checks N q s log w ctx xs cs)) :
    Proof Δ (checks N q t log w ctx xs cs) :=
  Control.moveBase (mapTwo .pairCode (mapTwo .pairCode (.refl N) (mapTwo .pairCode (.refl q)
    (mapTwo .pairCode e (.refl log)))) (.refl w)) old

def rows (k : Nat) (driver : Program 3) (g i table log w ctx xs cs : Term n) :=
  let row := here k driver g i
  checks (header g).budget table (snapshot k row.log row.board) log w ctx xs cs

def draw (step : Proof Δ (drawn k driver g i y j a e))
    (old : Proof Δ (rows k driver g i table log w ctx xs cs)) :
    Proof Δ (rows k driver g (.unary .succ i) table log w ctx xs cs) := by
  have eq := Proof.conjRight (.conjRight (.conjRight step))
  exact move (Paste.viewEq k (.conjLeft eq) (.conjRight eq))
    (birth (header g).budget .zero j a e (pay old))

def pairStep (step : Proof Δ (ChoiceBatch.switched k driver g i a))
    (old : Proof Δ (rows k driver g i table log w ctx xs cs)) :
    Proof Δ (rows k driver g (.unary .succ i) table log w ctx xs cs) := by
  let now := here k driver g i
  let N := (header g).budget
  let base := debit now.board
  let u := Series.body k N now.log base a 1
  have first := birth N (Series.flag 0) a .one (.binary (Machine.upperEdges k) base a) (pay old)
  have second := birth N (Series.flag 1) a .one (.binary (Machine.upperEdges k) u a) first
  have eq := Proof.conjRight (.conjRight (.conjRight step))
  exact move (Paste.viewEq k (.conjLeft eq) (.conjRight eq)) second
end Direct
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
