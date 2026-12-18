import TimeTravelZF.BoundaryTableNestedDecodedStep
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

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

/-- The local data needed to run a source instruction, with the table position
and the environment measured on the current physical board. -/
def running (k : Nat) (driver scanner : Program 3) (p i table pc x log w xs ctx cs shelf : Term n) :=
  let g := SourceBudget.input k p
  let src := here k driver g i
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) i g)
    (.conj (Placement.part table pc x)
    (.conj (Ordinary.entry src.board (Travel.Funding.depth x))
    (.conj (covered k p x)
    (.conj (Env.live (width k src.board) (Env.obj w))
    (.conj (WidthScan.valid x (size (Env.obj w)))
    (.conj (active k driver g i table log (size log) w ctx xs cs)
    (.conj (Store.holds k (header g).budget table src.log log shelf)
      (TreeScan.provesAt scanner x ctx))))))))

def transferCost (eq : Proof Δ (.eq x y))
    (old : Proof Δ (Ordinary.entry b (Travel.Funding.depth x))) :
    Proof Δ (Ordinary.entry b (Travel.Funding.depth y)) := by
  have h := SourceBudget.depthEq eq
  have double := mapTwo .add h h
  have cost := mapTwo .add double double
  exact .conjIntro (.conjLeft old) (replaceBound (.refl _)
    (mapOne .succ (mapOne .succ (mapOne .succ (mapOne .succ (mapOne .succ cost))))) (.conjRight old))

def requestAt (x pc log w xs ctx ann kids cs shelf : Term n) :=
  tagged 4 (payload pc (TreeScan.argument x) (lhs x) (rhs x) log w xs ctx ann kids cs shelf)

def launch (old : Proof Δ (running k (run one k init rest decide) scanner p i table pc x log w xs ctx cs shelf))
    (enabled : Proof Δ (TreeScan.enabled cutRule scanner x ctx))
    (cmd : Proof Δ (.eq (pendingAt one k init rest decide (SourceBudget.input k p) i)
      (requestAt x pc log w xs ctx ann kids cs shelf))) :
    Proof Δ (beforeStep k one init rest decide p i table pc (TreeScan.argument x)
      (lhs x) (rhs x) log w xs ctx ann kids cs shelf) := by
  have shape := Proof.conjLeft (cutElim (rule := scanner) (x := x) (g := ctx)
    (.conjLeft enabled) (.conjRight enabled))
  have src := Proof.conjRight old
  have site := Placement.place (Placement.expand (Proof.conjLeft src) (mapOne tableCode shape))
  have amounts := Proof.conjRight src
  have data := Proof.conjRight (Proof.conjRight amounts)
  have rows := Proof.conjRight (Proof.conjRight data)
  exact .conjIntro (.conjLeft old) (.conjIntro cmd (.conjIntro site
    (.conjIntro (transferCost shape (.conjLeft amounts))
    (.conjIntro (replaceBound (.refl _) (SourceBudget.demandEq shape) (.conjLeft (.conjRight amounts)))
    (.conjIntro (.conjLeft data)
    (.conjIntro (WidthScan.change shape (.refl _) (.conjLeft (.conjRight data)))
    (.conjIntro (.conjLeft rows) (.conjLeft (.conjRight rows)))))))))

def preserveEnv
    (args : Proof Δ (beforeStep k one init rest decide p i table pc F l R log w xs ctx ann kids cs shelf)) :
    let driver := run one k init rest decide
    let g := SourceBudget.input k p
    Proof Δ (Env.live (width k (here k driver g (.unary .succ (.unary .succ i))).board) (Env.obj w)) := by
  let driver := run one k init rest decide
  let g := SourceBudget.input k p
  have now := Proof.conjLeft (recoverCurrent (Proof.conjLeft args))
  have steps := trace (Proof.conjLeft (Proof.conjRight args))
  have cost := Proof.conjRight (Proof.conjRight (Proof.conjRight args))
  have entry := Proof.conjLeft cost
  have amount := Proof.conjLeft (Proof.conjRight cost)
  have env := Proof.conjLeft (Proof.conjRight (Proof.conjRight cost))
  have funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell F ctx l R)) :=
    .conjIntro entry (extendBound (spare k p amount) (withinNext (withinSelf _)))
  have ready := ChoiceBatch.prepare now (.conjLeft steps) (.conjLeft (.conjRight steps)) (.refl _) funds
  have widthEq := cutWidth now (.conjLeft steps) entry (.conjLeft (.conjLeft (.conjRight ready)))
  exact replaceBound widthEq.symmEq (.refl _) (withinNext (withinNext (withinNext env)))

def runningRight
    (args : Proof Δ (beforeStep k one init rest decide p i table pc F l R log w xs ctx ann kids cs shelf))
    (child : Proof Δ (TreeScan.provesAt scanner R (deniedCtx F ctx))) :
    let driver := run one k init rest decide
    let g := SourceBudget.input k p
    let j := Term.unary .succ (.unary .succ i)
    Proof Δ (.conj (.eq (.binary (program k) g (pendingAt one k init rest decide g j))
      (output k driver g i pc F l R log w xs ctx ann kids cs shelf))
      (running k driver scanner p j table (.binary skipLeft pc l) R
        (extendedLog k driver g i pc F l log w xs ctx ann kids) w
        (TreeScan.push (proofValue k driver g i pc l w xs) xs) (deniedCtx F ctx)
        (TreeScan.push (certAt k driver g i pc F l log w xs ctx ann kids) cs) (Travel.snoc shelf cs))) := by
  have done := stepProof args
  have data := Proof.conjRight (Proof.conjRight done)
  have saved := Proof.conjRight (Proof.conjRight data)
  have tail := Proof.conjRight (Proof.conjRight saved)
  exact .conjIntro (.conjLeft done) (.conjIntro (.conjLeft data)
    (.conjIntro (.conjLeft (.conjRight data)) (.conjIntro (.conjLeft (.conjRight tail))
    (.conjIntro (.conjLeft (.conjRight done)) (.conjIntro (preserveEnv args)
    (.conjIntro (.conjLeft tail) (.conjIntro (.conjLeft (.conjRight saved))
    (.conjIntro (.conjLeft saved) child))))))))

end Decode

end Dispatch

end Fresh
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
