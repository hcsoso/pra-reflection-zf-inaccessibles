import TimeTravelZF.BoundaryTableTen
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

def middlePC (pc l : Term n) := Term.unary .succ (.binary skipLeft pc l)
def finalPC (pc l o : Term n) := Term.binary skipLeft (middlePC pc l) o
def middleDeps (k : Nat) (driver : Program 3) (g i pc l w xs : Term n) :=
  TreeScan.push (proofValue k driver g i pc l w xs) xs
def branchDeps (k : Nat) (driver : Program 3) (g i pc f l w ctx xs a b : Term n) :=
  let atom := joinCode 2 a b
  let row := TreeScan.push (neg (joinCode 9 atom (neg f))) ctx
  let values := middleDeps k driver g i pc l w xs
  TreeScan.push (Inputs.pick row values atom) values
def finalDeps (k : Nat) (driver : Program 3) (g i pc f l o w ctx xs a b : Term n) :=
  let deps := branchDeps k driver g i pc f l w ctx xs a b
  TreeScan.push (proofValue k driver g (two i) (middlePC pc l) o w deps)
    (middleDeps k driver g i pc l w xs)

def arrivalAtGrade (carrier : Term n) (k : Nat) (driver : Program 3) (g i table pc f l o h w ctx xs a b : Term n) :=
  let N := (header g).budget
  let T := newNote k driver g i pc l w xs
  let mid := here k driver g (.unary .succ i)
  let base := debit mid.board
  let v := Series.body k N mid.log base .zero 1
  let I := time k N mid.log base .zero 0
  let J := time k N mid.log base .zero 1
  let P := indices (Series.handle k N mid.log base .zero 0)
  let Q := indices (Series.handle k N mid.log base .zero 1)
  let j := two i
  let t₁ := newNote k driver g j (middlePC pc l) o w (branchDeps k driver g i pc f l w ctx xs a b)
  let mid := here k driver g (.unary .succ j)
  let base := debit mid.board
  let u₁ := Series.body k N mid.log base .zero 1
  let A₁ := time k N mid.log base .zero 0
  let B₁ := time k N mid.log base .zero 1
  let C₁ := indices (Series.handle k N mid.log base .zero 0)
  let D₁ := indices (Series.handle k N mid.log base .zero 1)
  let s := two j
  let t := newNote k driver g s (finalPC pc l o) h w (finalDeps k driver g i pc f l o w ctx xs a b)
  let mid := here k driver g (.unary .succ s)
  let base := debit mid.board
  let u := Series.body k N mid.log base .zero 1
  let A := time k N mid.log base .zero 0
  let B := time k N mid.log base .zero 1
  let C := indices (Series.handle k N mid.log base .zero 0)
  let D := indices (Series.handle k N mid.log base .zero 1)
  served k driver g (two s) table carrier t w u .zero A B N C D t₁ u₁ .zero A₁ B₁ N C₁ D₁ T v .zero I J N P Q

abbrev arrival (k : Nat) (driver : Program 3) (g i table pc f l o h w ctx xs a b : Term n) :=
  arrivalAtGrade f k driver g i table pc f l o h w ctx xs a b

set_option maxHeartbeats 900000 in
def arrive {ann₁ kids₁ : Term n}
    (state : Proof Δ (flightResult k driver p i table pc f l o h Z U log w ctx xs cs ann kids a b ann₁ kids₁ d m X))
    (grade : Proof Δ (.eq (here k driver (SourceBudget.input k p) (two (two (two (two i))))).grade (required f)))
    (fit : Proof Δ (slotBound k (pt w b)))
    (data : Proof Δ (measures k driver (SourceBudget.input k p) i (finalPC pc l o) h w
      (finalDeps k driver (SourceBudget.input k p) i pc f l o w ctx xs a b)))
    (tick : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (two (two (two (two i)))))
      (askDraw (Permanent.roof (pt w b)))))
    (cmd : Proof Δ (.eq (inputAt k driver (SourceBudget.input k p) (.unary .succ (two (two (two (two i))))))
      (serviceCommand k (width k (here k driver (SourceBudget.input k p) i).board) f))) :
    Proof Δ (arrival k driver (SourceBudget.input k p) i table pc f l o h w ctx xs a b) :=
  serve (.conjRight (.conjRight state)) grade fit (.conjLeft data)
    (.conjLeft (.conjRight data)) (.conjRight (.conjRight data)) tick cmd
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
