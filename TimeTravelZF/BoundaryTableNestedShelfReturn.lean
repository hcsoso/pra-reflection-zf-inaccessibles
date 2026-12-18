import TimeTravelZF.BoundaryTableNestedShelf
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

def onReturn (step : Proof Δ (Regularity.afterTrip k driver g i X Y Z J a d v pivot H))
    (old : Proof Δ (valid k N table (here k driver g i).log v log bound y ctx xs cs)) :
    let dst := here k driver g (.unary .succ i)
    Proof Δ (valid k N table dst.log dst.board log bound y ctx xs cs) :=
  rows old (fun h => Nested.afterTrip (PRA.under _ step) h)

def across (pc w d : Term n)
    (step : Proof Δ (matchesRow (Batch.Mixed.now k policy g (.unary .succ i))
      (History.Insertion.issue k (header g) src₀ a)))
    (post : Proof Δ (Batch.Mixed.post k policy g i p b))
    (old : Proof Δ (valid k (header g).budget table src₀.log
      (Batch.Mixed.callerPage k (header g).budget p b) log bound y ctx xs cs)) :
    let dst := Batch.Mixed.now k policy g (Ordinary.bump 4 i)
    Proof Δ (valid k (header g).budget table dst.log dst.board
      (finalLog k policy g i log pc w d src₀) bound y ctx xs cs) :=
  rows old (fun h => Nested.across pc w d (PRA.under _ step) (PRA.under _ post) h)

def fromContext (old : Proof Δ (valid k N table p b log bound y ctx xs cs))
    (hit : Proof Δ (mem ctx (Exit.neg f))) :
    let c := Inputs.pick ctx cs (Exit.neg f)
    let x := Inputs.pick ctx xs (Exit.neg f)
    Proof Δ (.conj (equalEnv y (owner c))
      (recovered k N table p b log bound (owner c) f x (Cert.pointer c))) := by
  have ticket := select old hit
  exact .conjIntro (.conjRight ticket) (denial (.conjLeft ticket))

def liveFromContext (step : Proof Δ (Regularity.afterTrip k driver g i X Y Z J a d v pivot H))
    (old : Proof Δ (valid k N table (here k driver g i).log (here k driver g i).board
      log bound y ctx xs cs))
    (hit : Proof Δ (mem ctx f))
    (paid : Proof Δ (Internal.lower (Merge.cap (Travel.fields a d pivot J Y)) (Denials.rank f))) :
    let dst := here k driver g (.unary .succ i)
    let c := Inputs.pick ctx cs f
    Proof Δ (.conj (equalEnv y (owner c))
      (Right.ready k N table dst.log dst.board log bound v (owner c) f
        (Right.run k v (Travel.fields a d pivot J Y) c))) := by
  have ticket := select old hit
  exact .conjIntro (.conjRight ticket) (Right.onReturn step (.conjLeft ticket) paid)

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
