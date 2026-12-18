import TimeTravelZF.BoundaryTableNestedServiceRows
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
namespace Service

def arrived (k : Nat) (driver : Program 3) (g i z : Term n) :=
  receipt k driver g i (note z) (saved z) (levelAt z)
    (first z) (second z) (amountAt z) (historyA z) (historyB z) (Carrier.formula true)

def after (k : Nat) (driver : Program 3) (g i table log bound ctx cs f shelf : Term n) :=
  let dst := here k driver g (.unary .succ i)
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) (.unary .succ i) g)
    (.conj (arrived k driver g i (selectedKey ctx cs f))
    (.conj (Store.holds k (header g).budget table dst.log log shelf)
      (restored k driver g i table log bound ctx cs f)))

def cross
    (old : Proof Δ (active k driver g i table log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f))) (hit : Proof Δ (mem ctx f))
    (checked : Proof Δ (Inputs.passes (checkCode k (compile k driver)) i g))
    (now : Proof Δ (current k (compile k driver) g i))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (request (note (selectedKey ctx cs f)) (Carrier.formula true))))
    (grade : Proof Δ (Internal.lower (here k driver g i).grade .one))
    (store : Proof Δ (Store.holds k (header g).budget table (here k driver g i).log log shelf)) :
    Proof Δ (after k driver g i table log bound ctx cs f shelf) := by
  let z := selectedKey ctx cs f
  have neg := fromContext old deny
  have ticket := Proof.conjRight neg
  have page := Proof.conjRight (Proof.conjRight (Proof.conjRight ticket))
  have reg := Proof.conjLeft (Proof.conjRight page)
  have funds := selectedSurplus old deny
  have price := Carrier.sufficient true (withinPrev funds) (Carrier.fundFromTree true funds grade)
  have done : Proof Δ (arrived k driver g i z) :=
    ChoiceBatch.call now cmd reg (.conjLeft price) (.conjRight price)
  have pass := (Inputs.yes (giveGuard (Proof.conjLeft (Proof.conjLeft done)))).eqTrans checked
  have rows := returnRows (Proof.conjLeft page) reg done
  have data := Proof.conjRight (Proof.conjRight (Proof.conjLeft done))
  have board := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have eq := Paste.viewEq k (Proof.conjLeft data) board
  have arg := Shelf.select old hit
  have matched := Restore.matchOwners eq (.conjLeft ticket) (.conjLeft neg) (.conjRight arg) rows
  have rel := resumeFrame (counter (note z)) (Proof.conjRight matched)
  have cmp := Proof.conjLeft (Proof.conjRight (Proof.conjLeft ticket))
  have cap := replaceBound (.refl _) (mapOne .succ (Proof.conjRight cmp))
    (Carrier.capAt (header g).budget _ funds)
  have copied := Proof.conjRight (liveFromContext (Proof.conjLeft done) old hit cap)
  exact .conjIntro pass (.conjIntro done (.conjIntro (Store.relocate (.conjLeft data) store)
    (.conjIntro (Path.Retain.PhysicalReturn.rebuildValid (.conjIntro (.conjLeft matched) rel) copied)
      (Path.Retain.samePacket _ _ _ _ _ _ _ _))))

end Service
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
