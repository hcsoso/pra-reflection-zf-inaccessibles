import TimeTravelZF.BoundaryTableLocatedLaw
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
open Aux.Replay.Numeric.Lowering (cellP fixed)
open Source.Quote (lit)
variable {fromSite toSite : Site} {side : Bool}

def unaryCharge {tag₀ ctx₀ sub : Program 2}
    (h : Proof Δ (Internal.lower N (demand (val (cellP 1 tag₀ ctx₀ sub (lit 0)))))) :
    Proof Δ (SourceBudget.branch N (val (cellP 1 tag₀ ctx₀ sub (lit 0))) (val sub)) :=
  SourceBudget.unaryBounds (Library.Encode.cell 1 (Library.Encode.ident _)
    (Library.Encode.ident _) (Library.Encode.ident _) Library.Encode.zero) h

def cutCharge {tag₀ ctx₀ sub other : Program 2}
    (h : Proof Δ (Internal.lower N (demand (val (cellP 3 (Aux.Replay.Numeric.Lowering.fixed 2 tag₀) ctx₀ sub other))))) :
    let parent := val (n := n) (cellP 3 (Aux.Replay.Numeric.Lowering.fixed 2 tag₀) ctx₀ sub other)
    Proof Δ (.conj (SourceBudget.branch N parent (val sub))
      (SourceBudget.branch N parent (val other))) :=
  .conjRight (SourceBudget.cutBounds (Library.Encode.two (Library.Encode.ident _)
    (Library.Encode.ident _) (Library.Encode.ident _) (Library.Encode.ident _)) h)

set_option maxHeartbeats 1200000 in
def edgeCharge (edge : Reach fromSite [side] (TreeScan.Library.advance fromSite side))
    (old : Proof Δ (Internal.lower N (demand (code fromSite)))) :
    Proof Δ (SourceBudget.branch N (code fromSite) (code (TreeScan.Library.advance fromSite side))) := by
  rcases fromSite with ⟨tree,a,b,γ⟩
  cases side <;> cases tree <;> try (apply False.elim; cases edge; done)
  all_goals
    simp only [Library.Encode.code,Library.Encode.raw,Source.Quote.addr,Source.Quote.op] at old
    first | exact unaryCharge old | exact Proof.conjLeft (cutCharge old)
          | exact Proof.conjRight (cutCharge old)

/-- The demand component is shared. Each edge leaves four units of
board fuel over and above the child's own requirement. -/
def allowanceAt (N x y : Term n) (distance : Nat) :=
  Formula.conj (Internal.lower N (demand y))
    (Internal.lower (Ordinary.need (Travel.Funding.depth x)) (Ordinary.bump (4*distance) (Ordinary.need (Travel.Funding.depth y))))

def prependCharge {distance : Nat} (step : Proof Δ (SourceBudget.branch N x y))
    (rest : Proof Δ (allowanceAt N y z distance)) :
    Proof Δ (allowanceAt N x z (distance+1)) :=
  .conjIntro (.conjLeft rest) (extendBound (Ordinary.margin (.conjLeft step))
    (Ordinary.liftBy 4 (.conjRight rest)))

def pathCharge {fromSite : Site} {bs : List Bool} (path : Reach fromSite bs toSite)
    (old : Proof Δ (Internal.lower N (demand (code fromSite)))) :
    Proof Δ (allowanceAt N (code fromSite) (code toSite) bs.length) := by
  match bs with
  | [] =>
    have eq : fromSite = toSite := path.read
    subst toSite
    exact .conjIntro old (withinSelf _)
  | bit :: tail =>
    have step := Library.Encode.uncons path
    have charge := edgeCharge step.1 old
    have rest := pathCharge (fromSite := Library.advance fromSite bit) (bs := tail)
      step.2 (Proof.conjRight charge)
    exact prependCharge charge rest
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
