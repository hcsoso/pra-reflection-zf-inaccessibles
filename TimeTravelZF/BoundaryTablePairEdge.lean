import TimeTravelZF.BoundaryTableBetween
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

open Travel.Birth (boundedEdge)

def pairEdgeAt (old : Proof Δ (checks N table s log y
      (TreeScan.push (joinCode 9 (joinCode 2 a b) f) ctx)
      (TreeScan.push x xs) (TreeScan.push c cs)))
    (guard : Proof Δ (Ledger.Physical.ok s c)) :
    Proof Δ (boundedEdge s (pt y a) (pt y b)) := by
  have data := Parametric.Checked.take (op := ByTable.testAt)
    (Inputs.change (Env.first _ _) (Env.first _ _) (Env.first _ _)
      (Inputs.atRow old (Grid.inside (lookupFirst _ _))))
  have tree := Proof.conjLeft data
  have children := Proof.impElim (Proof.conjLeft (Proof.conjRight (readPhysical tree guard))) (headEq _ _)
  have left := Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _)
    (Proof.conjLeft (Proof.conjRight (Parametric.split tree)))
  have root := readPhysical left (Proof.conjLeft children)
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have entry := Ledger.Physical.reindex (mapTwo getDefault eq (ProofTree.leftField 2 _ _))
    (mapTwo getDefault eq (ProofTree.rightField 2 _ _)) (Proof.conjLeft root)
  exact .impElim (.conjRight (.conjRight entry)) (headEq _ _)

def originalObjects (k : Nat) (driver : Program 3) (g i pc l w deps : Term n) :
    Proof Δ (.eq (Env.obj (Context.resume (newNote k driver g i pc l w deps))) (Env.obj w)) := by
  let t := newNote k driver g i pc l w deps
  have eq : Proof Δ (.eq (Annotation.frame t) w) :=
    .conjRight (Support.Check.header _ _ _ _ _ _ _ _ _ _ _)
  exact (Proof.conjLeft (Context.branchEnv (counter t) (Annotation.frame t))).eqTrans
    (mapOne .leftCode (mapOne bindings eq))

def interval (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i (SourceBudget.input k p)))
    (edge : Proof Δ (boundedEdge (snapshot k (here k driver (SourceBudget.input k p) i).log
      (here k driver (SourceBudget.input k p) i).board) (pt y a) (pt y b)))
    (eq : Proof Δ (.eq (Env.obj y) (Env.obj w)))
    (slot : Proof Δ (slotBound k (pt w b))) :
    Proof Δ (Frame.inside k (here k driver (SourceBudget.input k p) i).board (pt w a) (pt w b)) := by
  have reached := Region.Archive.reached ok
  have ordered := Proof.conjLeft (Proof.conjLeft (Proof.conjRight reached))
  have atW := Control.unpackEdge (Paste.reindex (mapTwo getDefault eq (.refl a))
    (mapTwo getDefault eq (.refl b)) edge)
  exact Region.regionOfEdge ordered (.conjRight (.conjRight atW)) slot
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
