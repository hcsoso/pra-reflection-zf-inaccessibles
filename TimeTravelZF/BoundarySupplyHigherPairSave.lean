import TimeTravelZF.BoundarySupplyHigherBundle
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


def pageRows (k : Nat) (N q p u log L w ctx xs cs : Term n) :=
  Formula.conj (.eq (size L) (size p)) (aligned N q (snapshot k p u) log L w ctx xs cs)

def freezeRows (h : Term n) (old : Proof Δ (bundle k N q p b log L w ctx xs cs)) :
    Proof Δ (pageRows k N q (savedPage p b) b log (savedPage L h) w ctx xs cs) := by
  have rest := Proof.conjRight (Proof.conjRight old)
  have lab := (Target.appendSize (Δ := Δ) L h).eqTrans (mapOne .succ (Proof.conjLeft rest))
  exact .conjIntro (lab.eqTrans (Target.appendSize _ _).symmEq)
    (appendAligned b h (syncOf old) (.conjRight rest))

def changePages (eq : Proof Δ (.eq P p)) (old : Proof Δ (pageRows k N q p u log L w ctx xs cs)) :
    Proof Δ (pageRows k N q P u log L w ctx xs cs) :=
  .conjIntro ((Proof.conjLeft old).eqTrans (mapOne Lists.size eq).symmEq)
    (moveAligned (Paste.viewEq k eq (.refl _)) (.conjRight old))

def pairSave (h j : Term n) (step : Proof Δ (ChoiceBatch.switched k driver g i a))
    (old : Proof Δ (bundle k (header g).budget q (here k driver g i).log
      (here k driver g i).board log L w ctx xs cs)) :
    let next := here k driver g (.unary .succ i)
    let labels := savedPage (savedPage L h) j
    Proof Δ (.conj (pageRows k (header g).budget q next.log (ChoiceBatch.savedAt k driver g i a)
      log labels w ctx xs cs)
      (bundle k (header g).budget q next.log next.board log labels w ctx xs cs)) := by
  let now := here k driver g i
  let N := (header g).budget
  let base := debit now.board
  let u := Series.body k N now.log base a 1
  have first := addBundle (Series.flag 0) a .one (.binary (Machine.upperEdges k) base a) h (payBundle old)
  have second := addBundle (Series.flag 1) a .one (.binary (Machine.upperEdges k) u a) j first
  have eq := Proof.conjRight (.conjRight (.conjRight step))
  exact .conjIntro (changePages (.conjLeft eq) (freezeRows j first))
    (bundleAt (.conjLeft eq) (.conjRight eq) second)

def extendRows (x : Term n) (old : Proof Δ (aligned N q s log L w ctx xs cs)) :
    Proof Δ (aligned N q s (Travel.snoc log x) L w ctx xs cs) :=
  .conjIntro (Move.append x (.conjLeft old)) (.conjRight old)

def resumeRows (eq : Proof Δ (.eq (Annotation.frame t) w))
    (old : Proof Δ (aligned N q s log L w ctx xs cs)) :
    Proof Δ (aligned N q s log L (Context.resume t) ctx xs cs) := by
  have frame := Context.branchEnv (Δ := Δ) (Annotation.counter t) (Annotation.frame t)
  have data := mapOne bindings eq
  have same : Proof Δ (Context.equalEnv (Context.resume t) w) :=
    .conjIntro ((Proof.conjLeft frame).eqTrans (mapOne .leftCode data))
      ((Proof.conjRight frame).eqTrans (mapOne .rightCode data))
  exact .conjIntro (Context.reframe same (.conjLeft old)) (.conjRight old)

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
