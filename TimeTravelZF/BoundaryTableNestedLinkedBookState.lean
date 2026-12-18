import TimeTravelZF.BoundaryTableNestedLinkedBookRun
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
variable {dst : Row n}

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

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

def current (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i labels log shelf : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  holds k labels src.log log shelf

def afterBlock (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i x log pc labels w shelf : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  current k init rest decide a (Ordinary.bump 4 i) (labelsAfter labels w (bodyArg x))
    (finalLog k pol g i log pc w (bodyArg x) src) (padLabels shelf 2)

def carry (pre : Proof Δ (Selected.entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs))
    (book : Proof Δ (current k init rest decide a i labels log shelf)) :
    Proof Δ (.conj (afterBlock k init rest decide a i x log pc labels w shelf)
      (Tail.complete k init rest decide a i x labels w shelf ctx cs)) := by
  have done := Selected.resume pre
  have path := Proof.conjLeft (Proof.conjLeft done)
  have run := Proof.conjLeft (Proof.conjRight path)
  have ready := Proof.conjLeft (Proof.conjRight done)
  have passed := Proof.conjLeft (Proof.conjLeft ready)
  have id := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached passed))
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjRight done))
  have out := through pc w (bodyArg x) (.conjLeft path) run (.conjLeft pre) rfl book
  exact .conjIntro out (Tail.establish pre (.conjIntro (.conjRight id)
    (lookup out (.conjLeft (.conjRight hit)))))

def live (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  Formula.conj (Restart.readyAt k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.conj (current k init rest decide a i labels log shelf)
    (.conj (Tail.checks labels (snapshot k src.log src.board) ctx xs cs)
      (.eq (Block.queued k init rest decide g i) (.ternary Prepare.router g (Batch.Mixed.reg k pol g i) next))))

def enabled (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x w ctx : Term n) :=
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) (SourceBudget.input k a) i
  Formula.conj (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)
    (Internal.lower (.numeral k) (level k src.board (pt w (firstArg x))))

def enter {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (ok : Proof Δ (enabled k init rest decide scanner a i x w ctx)) :
    Proof Δ (Prepare.routed k init rest decide scanner a i x table log pc labels w shelf ctx xs cs next) := by
  have data := Proof.conjRight (Proof.conjRight pre)
  exact .conjIntro (.conjLeft pre) (.conjIntro (.conjLeft ok)
    (.conjIntro (.conjLeft (.conjLeft data)) (.conjIntro (.conjRight (.conjLeft data))
      (.conjIntro (.conjRight ok) (.conjRight data)))))

end Book

end Tail

end Selected

end Source

end Edges

end Active

end Labels

end Controller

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
