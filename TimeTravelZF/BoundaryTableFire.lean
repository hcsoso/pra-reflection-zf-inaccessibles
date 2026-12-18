import TimeTravelZF.BoundaryTableTarget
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

def restoration (k : Nat) (driver : Program 3)
    (g j table pc F l H xs ctx cs t W m u b A B c C D : Term n) :=
  Formula.conj (OrdinaryCall.delivered k driver g j table F t W m u b A B c C D)
    (.conj (.eq (counter t) pc)
    (.conj (.eq (Annotation.left t) l)
    (.conj (.eq (Annotation.deps t) xs)
      (rows k driver g (.unary .succ j) table H (Context.resume t) ctx xs cs))))

def fire (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) j (SourceBudget.input k p)))
    (le : Proof Δ (Internal.lower j (two i)))
    (e : Proof Δ (.eq H (Travel.cat
      (extendedLog k driver (SourceBudget.input k p) i pc F l log w xs ctx ann kids) a)))
    (idx : Proof Δ (.eq (Links.number r) (size log)))
    (src : Proof Δ (newCall k driver (SourceBudget.input k p) i table pc F l log w xs ctx ann kids))
    (saved : Proof Δ (archiveAt k driver (SourceBudget.input k p) i table pc F l log w xs ctx ann kids cs))
    (now : Proof Δ (armed k driver (SourceBudget.input k p) j table H F x t r W m u b A B c C D))
    (cmd : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) j) (OrdinaryCall.request t F)))
    (grade : Proof Δ (Internal.lower (here k driver (SourceBudget.input k p) j).grade (Denials.rank F))) :
    Proof Δ (restoration k driver (SourceBudget.input k p) j table pc F l H xs ctx cs t W m u b A B c C D) := by
  have loc : Proof Δ (.eq (Links.number (reference log F ctx ann kids)) (size log)) :=
    pairFields.left _ _
  have fields := pointsBack e idx src now
  have kept := retrieve ok le e (idx.eqTrans loc.symmEq) src now saved
  have done := OrdinaryCall.fire now ok (.conjLeft (Control.recover ok)) cmd grade
  have trip := Proof.conjLeft (.conjLeft (.conjRight (.conjLeft done)))
  exact .conjIntro done (.conjIntro (.conjLeft fields) (.conjIntro (.conjLeft (.conjRight fields))
    (.conjIntro (.conjRight (.conjRight fields)) (land trip kept))))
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
