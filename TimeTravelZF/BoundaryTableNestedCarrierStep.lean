import TimeTravelZF.BoundaryTableNestedCarrier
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

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

variable {shelf : Term n}
namespace Carrier
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Graded renaming fire → fireWith
open Denials (rank)
def atClash (old : Proof Δ (Shelf.active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) (hit : Proof Δ (mem ctx f))
    (done : Proof Δ (payment k driver g i table F (selectedKey ctx cs f))) :
    Proof Δ (Restore.matched k driver g i ctx cs f) := by
  have neg := Shelf.fromContext old deny
  have arg := Shelf.select old hit
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft done))
  have data := Proof.conjRight (Proof.conjRight (Proof.conjLeft receipt))
  have board := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have eq := Paste.viewEq k (Proof.conjLeft data) board
  exact Restore.matchOwners eq (.conjLeft (.conjRight neg)) (.conjLeft neg) (.conjRight arg) (.conjRight done)

def restoreTail (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f)))))
    (done : Proof Δ (payment k driver g i table F (selectedKey ctx cs f)))
    (oldTail : Proof Δ (stored k (header g).budget table (here k driver g i).log log shelf
      (selectedKey ctx cs f))) :
    let z := selectedKey ctx cs f
    Proof Δ (active k driver g (.unary .succ i) table log bound (target ctx cs f)
      (savedCtx z) (savedXs z) (savedTrees shelf z)) := by
  have addr := originAt old deny nz
  have larger := increase (withinPrev (Proof.conjLeft addr)) oldTail
  have anchored := rows larger (fun h => Nested.change (.refl _) (PRA.under _ (Proof.conjRight addr).symmEq) h)
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft done))
  exact reframe (ProofTree.Context.branchEnv _ _) (onReturn (Proof.conjLeft receipt) anchored)


def next (k : Nat) (driver : Program 3) (g i table log bound ctx cs f shelf F : Term n) :=
  let z := selectedKey ctx cs f
  let dst := here k driver g (.unary .succ i)
  Formula.conj (payment k driver g i table F z)
    (.conj (Store.holds k (header g).budget table dst.log log shelf)
      (resumedAt k driver g i table log bound ctx cs f shelf))

def advance (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) (hit : Proof Δ (mem ctx f))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f)))))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (request (note (selectedKey ctx cs f)) F)))
    (price : Proof Δ (Internal.lower (amountAt (selectedKey ctx cs f)) (required F)))
    (le : Proof Δ (Internal.lower (here k driver g i).grade (rank F)))
    (store : Proof Δ (Store.holds k (header g).budget table (here k driver g i).log log shelf)) :
    Proof Δ (next k driver g i table log bound ctx cs f shelf F) := by
  have done := check old deny hit nz checked now cmd price le
  have eq := atClash old deny hit (Proof.conjLeft done)
  have rel := resumeFrame (counter (note (selectedKey ctx cs f))) (Proof.conjRight eq)
  have tail := restoreTail old deny nz (Proof.conjLeft done) (Store.selected store old deny)
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjLeft done)))
  have same := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft receipt)))
  exact .conjIntro (.conjLeft done) (.conjIntro (Store.relocate same store)
    (insert tail (Path.Retain.PhysicalReturn.rebuildValid (.conjIntro (.conjLeft eq) rel) (.conjRight done))))

end Carrier
end Shelf
end Nested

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
