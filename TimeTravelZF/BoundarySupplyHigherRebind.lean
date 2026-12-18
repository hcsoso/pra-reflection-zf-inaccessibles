import TimeTravelZF.BoundarySupplyHigherMatch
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

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)

namespace Waiting

def rebind (frame : Proof Δ (.eq (Annotation.frame T) (Annotation.frame t)))
    (old : Proof Δ (pageRows k N q p u log L (Context.resume t) ctx xs cs)) :
    Proof Δ (pageRows k N q p u log L (Context.resume T) ctx xs cs) := by
  have left := Context.branchEnv (Δ := Δ) (Annotation.counter (T))
    (Annotation.frame (T))
  have right := Context.branchEnv (Δ := Δ) (Annotation.counter t) (Annotation.frame t)
  have data := mapOne bindings frame
  have same : Proof Δ (Context.equalEnv (Context.resume T) (Context.resume t)) :=
    .conjIntro ((Proof.conjLeft left).eqTrans ((mapOne .leftCode data).eqTrans (Proof.conjLeft right).symmEq))
      ((Proof.conjRight left).eqTrans ((mapOne .rightCode data).eqTrans (Proof.conjRight right).symmEq))
  exact .conjIntro (.conjLeft old)
    (.conjIntro (Context.reframe same (.conjLeft (.conjRight old))) (.conjRight (.conjRight old)))

def relocate (e : Proof Δ (.eq H (Travel.cat log a)))
    (same : Proof Δ (.conj (.eq (Annotation.frame T) (Annotation.frame t))
      (.eq (Prefix.Check.body k v) (Prefix.Check.body k u))))
    (old : Proof Δ (pageRows k N q p u log L (Context.resume t) ctx xs cs)) :
    Proof Δ (pageRows k N q p v H L (Context.resume T) ctx xs cs) := by
  have dst := rebind (Proof.conjLeft same) old
  have view : Proof Δ (.eq (snapshot k p v) (snapshot k p u)) :=
    mapTwo .pairCode (.refl _) (.conjRight same)
  exact .conjIntro (.conjLeft old) (moveAligned view (laterRows e (.conjRight dst)))

end Waiting
end Control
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
