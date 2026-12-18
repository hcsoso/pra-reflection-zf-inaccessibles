import TimeTravelZF.BoundaryTableStoreLaw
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

def retrieve (ok : Proof Δ (Inputs.passes (checkCode k (compile k driver)) j g))
    (le : Proof Δ (Internal.lower j i))
    (e : Proof Δ (.eq H (Travel.cat log a)))
    (idx : Proof Δ (.eq (Links.number R) (Links.number r)))
    (old : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D))
    (now : Proof Δ (armed k driver g j table H F y T R W M v b I J E P Q))
    (src : Proof Δ (stored k driver g i table log w ctx xs cs u)) :
    Proof Δ (stored k driver g j table H (Context.resume T) ctx xs cs v) := by
  have kept := Waiting.keep ok le src
  have same := Control.Waiting.sameBoard e idx old now
  have orig := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft old))))
  have frame := (Proof.conjLeft same).eqTrans orig
  have data := mapOne bindings frame
  have branch := Context.branchEnv (Δ := Δ) (Annotation.counter T) (Annotation.frame T)
  have env : Proof Δ (Context.equalEnv (Context.resume T) w) :=
    .conjIntro ((Proof.conjLeft branch).eqTrans (mapOne .leftCode data))
      ((Proof.conjRight branch).eqTrans (mapOne .rightCode data))
  have view : Proof Δ (.eq (snapshot k (here k driver g j).log v) (snapshot k (here k driver g j).log u)) :=
    mapTwo .pairCode (.refl _) (.conjRight same)
  exact move view (ByTable.reframe env (ByTable.changeLog e (ByTable.suffixRows a kept)))

def thaw (b a d v j z : Term n)
    (old : Proof Δ (checks N q (snapshot k p u) log w ctx xs cs)) :
    Proof Δ (checks N q (Control.returned k p u b a d v j z) log w ctx xs cs) := by
  refine ByTable.keep ?_ ?_ ?_ old
  · rw [Preserve.riseSnapshot,Control.riseReturned]
    exact Saved.restoreLink _ _ _ _ _ _ _ _ _ _
  all_goals simp only [Preserve.riseSnapshot,Control.riseReturned]; exact Saved.directed _ _ _ _ _ _ _ _ _

def land (step : Proof Δ (Regularity.afterTrip k driver g i x y s r a d u v H))
    (src : Proof Δ (stored k driver g i table log w ctx xs cs u)) :
    Proof Δ (rows k driver g (.unary .succ i) table log w ctx xs cs) := by
  have data := Proof.conjRight (Proof.conjRight step)
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  exact move (Paste.viewEq k (.conjLeft data) out)
    (thaw (here k driver g i).board a d v r y src)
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
