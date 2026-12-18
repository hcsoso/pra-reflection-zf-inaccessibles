import TimeTravelZF.BoundaryTableTowerLaw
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

namespace Fixed
open Source.Quote (contextP form addr lit)
open TreeScan.Library.Encode (raw)
variable {fromSite toSite : Site} {side : Bool}

def nextPC (s : Site) (side : Bool) (pc : Term n) : Term n :=
  match s.tree with
  | .cut A u _ => if side then .binary skipLeft pc (Library.Encode.raw u (A :: s.gamma)) else .unary .succ pc
  | _ => pc

def offset (s : Site) (pc : Term n) : List Bool → Term n
  | [] => pc
  | bit :: tail => offset (TreeScan.Library.advance s bit) (nextPC s bit pc) tail

def adjust (e : Proof Δ (.eq x y)) (old : Proof Δ (Placement.part table pc x)) :
    Proof Δ (Placement.part table pc y) :=
  Placement.place (Placement.expand old (mapOne tableCode e))

def passOne {tag₀ ctx₀ sub : Program 2}
    (old : Proof Δ (Placement.part table pc
      (val (Aux.Replay.Numeric.Lowering.cellP 1 tag₀ ctx₀ sub (lit 0))))) :
    Proof Δ (Placement.part table pc (val sub)) :=
  Placement.unary (u := val tag₀) (ctx := val ctx₀)
    (adjust (Library.Encode.cell 1 (Library.Encode.ident _) (Library.Encode.ident _)
      (Library.Encode.ident _) Library.Encode.zero) old)

def passCut {tag₀ ctx₀ sub other : Program 2}
    (old : Proof Δ (Placement.part table pc
      (val (Aux.Replay.Numeric.Lowering.cellP 3 (Aux.Replay.Numeric.Lowering.fixed 2 tag₀) ctx₀ sub other)))) :
    Placement.Children Δ table pc (val sub) (val other) :=
  Placement.cut (adjust (Library.Encode.two (Library.Encode.ident _) (Library.Encode.ident _)
    (Library.Encode.ident _) (Library.Encode.ident _)) old)

set_option maxHeartbeats 1200000 in
def singleStep (edge : Reach fromSite [side] (TreeScan.Library.advance fromSite side))
    (old : Proof Δ (Placement.part table pc (code fromSite))) :
    Proof Δ (Placement.part table (nextPC fromSite side pc)
      (code (TreeScan.Library.advance fromSite side))) := by
  rcases fromSite with ⟨tree,a,b,γ⟩
  cases side <;> cases tree <;> try (apply False.elim; cases edge; done)
  all_goals
    simp only [Library.Encode.code,Library.Encode.raw,Source.Quote.addr,Source.Quote.op] at old
    first | exact passOne old | exact (passCut old).left | exact (passCut old).right

def followPC {fromSite : Site} {pc : Term n} {bs : List Bool} (path : Reach fromSite bs toSite)
    (old : Proof Δ (Placement.part table pc (code fromSite))) :
    Proof Δ (Placement.part table (offset fromSite pc bs) (code toSite)) := by
  match bs with
  | [] =>
    have eq : fromSite = toSite := path.read
    subst toSite
    exact old
  | bit :: tail =>
    have step := Library.Encode.uncons path
    exact followPC (fromSite := Library.advance fromSite bit) (bs := tail) (pc := nextPC fromSite bit pc) step.2 (singleStep step.1 old)
termination_by structural bs

end Fixed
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
