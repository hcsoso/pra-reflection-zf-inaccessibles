import TimeTravelZF.BoundaryTableNestedPlan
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

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

def state (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx cs shelf : Term n) :=
  let g := SourceBudget.input k p
  let driver := driverCode k init rest decide
  Formula.conj (running k driver scanner p i table pc x log w xs ctx cs shelf)
    (.conj (holds k scanner p log)
    (.conj (reserve k driver p i)
      (.eq (queue k init rest decide g i) (.unary selectCode (branch pc x w ctx xs cs log shelf)))))

def atRight (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx cs shelf : Term n) :=
  let driver := driverCode k init rest decide
  let g := SourceBudget.input k p
  let f := TreeScan.argument x
  let l := lhs x
  state k init rest decide scanner p (.unary .succ (.unary .succ i)) table (.binary skipLeft pc l)
    (rhs x) (extendedLog k driver g i pc f l log w xs ctx .zero .zero) w
    (TreeScan.push (proofValue k driver g i pc l w xs) xs) (deniedCtx f ctx)
    (TreeScan.push (certAt k driver g i pc f l log w xs ctx .zero .zero) cs) (Travel.snoc shelf cs)

def enterRight
    (old : Proof Δ (state k init rest decide scanner p i table pc x log w xs ctx cs shelf))
    (enabled : Proof Δ (TreeScan.enabled cutRule scanner x ctx)) :
    Proof Δ (atRight k init rest decide scanner p i table pc x log w xs ctx cs shelf) := by
  let driver := driverCode k init rest decide
  let g := SourceBudget.input k p
  let f := TreeScan.argument x
  let l := lhs x
  let j := Term.unary .succ (.unary .succ i)
  have start := Proof.conjLeft old
  have archive := Proof.conjRight old
  have extra := Proof.conjRight archive
  have moves := cutTrace ((Proof.conjRight extra).eqTrans (cutCommand pc w xs cs log shelf enabled))
  have tick := Proof.conjLeft moves
  have choosePair := Proof.conjLeft (Proof.conjRight moves)
  have data := cutElim (rule := scanner) (x := x) (g := ctx) (.conjLeft enabled) (.conjRight enabled)
  have eq := Proof.conjLeft data
  have src := Proof.conjRight start
  have site := Placement.place (Placement.expand (Proof.conjLeft src) (mapOne tableCode eq))
  have prices := Proof.conjRight src
  have entry := transferCost eq (Proof.conjLeft prices)
  have cost := replaceBound (.refl _) (SourceBudget.demandEq eq) (Proof.conjLeft (Proof.conjRight prices))
  have envs := Proof.conjRight (Proof.conjRight prices)
  have env := Proof.conjLeft envs
  have fit := WidthScan.change eq (.refl _) (Proof.conjLeft (Proof.conjRight envs))
  have rows := Proof.conjRight (Proof.conjRight envs)
  have args : Proof Δ (beginCut k driver p i table pc f l (rhs x) log w xs ctx cs shelf) :=
    .conjIntro (.conjLeft start) (.conjIntro tick (.conjIntro choosePair
      (.conjIntro site (.conjIntro entry (.conjIntro cost (.conjIntro env (.conjIntro fit
        (.conjIntro (.conjLeft rows) (.conjLeft (.conjRight rows))))))))))
  have done := Fresh.issue .zero .zero args
  have opened := Proof.conjLeft done
  have store := Proof.conjRight opened
  have tail := Proof.conjRight (Proof.conjRight store)
  have now := Proof.conjLeft (recoverCurrent (Proof.conjLeft start))
  have funds : Proof Δ (SourceBudget.funds (header g).budget (here k driver g i).board (cutCell f ctx l (rhs x))) :=
    .conjIntro entry (extendBound (spare k p cost) (withinNext (withinSelf _)))
  have ready := ChoiceBatch.prepare now tick choosePair (.refl _) funds
  have widthEq := cutWidth now tick entry (.conjLeft (.conjLeft (Proof.conjRight ready)))
  have atEnd := replaceBound widthEq.symmEq (.refl _) (withinNext (withinNext (withinNext env)))
  have live := replaceBound (progressWidth now tick entry).symmEq (.refl _) (withinNext env)
  have trees := Proof.conjRight data
  have saved := appendCut (pc := pc) (ann := .zero) (kids := .zero) (xs := xs)
    (driver := driver) (g := g) (i := i) (Proof.conjLeft archive)
    (.conjIntro (.conjLeft trees) (.conjIntro (.conjLeft (.conjRight (WidthScan.cutParts fit)))
      (.conjIntro (.conjLeft (.conjRight done)) live)))
  have grade := cutGrade tick choosePair (Ordinary.live (.conjLeft prices))
  have read := evaluate (Δ := Δ) k g (regs k driver g j) (regs k driver g (.unary .succ i))
    pc f l (rhs x) log w xs ctx .zero .zero cs shelf
  rw [actual] at read
  have q := (Proof.conjRight (Proof.conjRight moves)).eqTrans (mapOne selectCode read)
  refine .conjIntro ?_ (.conjIntro saved (.conjIntro
    (replaceBound grade.symmEq (.refl _) (.conjLeft extra)) q))
  exact .conjIntro (.conjLeft opened) (.conjIntro (Placement.cut site).right
    (.conjIntro (.conjLeft (.conjLeft (.conjRight tail))) (.conjIntro (.conjRight (.conjRight done))
    (.conjIntro atEnd (.conjIntro (.conjLeft tail) (.conjIntro (.conjLeft (.conjRight store))
    (.conjIntro (.conjLeft store) (.conjRight trees))))))))

end Schedule

end SourceLog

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
