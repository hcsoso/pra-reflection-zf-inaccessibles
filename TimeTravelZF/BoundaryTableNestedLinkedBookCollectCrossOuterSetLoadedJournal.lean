import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedAnchors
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

namespace Collection

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Journal
set_option pp.maxSteps 180
set_option maxHeartbeats 360000
open TreeScan.ClosedUse (form)

def slotFrame (j i : Nat) : Term n := extend (older j Reindex.emptyFrame i) i

def put (j i : Nat) (r : Request) (g log : Term n) :=
  let k := j+1
  logged (r.index+1) k (header g).budget (keyAtRoot k g) (marker k g) (priorBoard k g)
    (tickAt k g 2) (tickAt k g 3) log (slotFrame j i) (form r.body)

def get (j i : Nat) (r : Request) (g log : Term n) :=
  let k := j+1
  entryAt (r.index+1) k (header g).budget (keyAtRoot k g) (marker k g) (priorBoard k g)
    (header g).height (tickAt k g 2) (tickAt k g 3) log (slotFrame j i) (form r.body)

/-- Within each level the roof reference precedes the collection
reference. Each record points back into its own strict prefix. -/
def book (j : Nat) (g : Term n) : Nat → Term n
  | 0 => .zero
  | i+1 => put j i .collection g (put j i .roofs g (book j g i))

def pairAt (j i : Nat) (g : Term n) : Responses n :=
  ⟨get j i .roofs g (book j g i),get j i .collection g (put j i .roofs g (book j g i))⟩

def ticketAt (j : Nat) (pol : Program 3) (a log : Term n) (i : Nat) (r : Request) (tape : Term n)
    (le : i ≤ j) :
    let k := j+1
    let g := SourceBudget.input k a
    let src := Batch.Mixed.now k pol g .zero
    Proof Δ (ok k (header g).budget (sourceTable k a) src.log src.board (put j i r g log)
      (Labels.initial k pol g) tape (slotFrame j i) (.neg r.body) (get j i r g log)) :=
  issue (A₀ := r.body) (m₀ := r.index) (k := j+1) (table := sourceTable (j+1) a)
    (labels := Labels.initial (j+1) pol (SourceBudget.input (j+1) a))
    (log := log) (tape := tape) (y := slotFrame j i) r.large (anchors (j+1) pol a)
    (envAt (r.index+1) j (SourceBudget.input (j+1) a) le)
    (r.fit (older j Reindex.emptyFrame i) (.numeral i)) (r.price j a)

def recorded (j : Nat) (pol : Program 3) (a tape : Term n) (i h : Nat) :=
  let k := j+1
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k pol g .zero
  callbacks k (header g).budget (sourceTable k a) src.log src.board (book j g h)
    (Labels.initial k pol g) tape (slotFrame j i) (pairAt j i g)

def continueAt (j i : Nat) (r : Request) (g : Term n) {A₀ : Aux.F} {item : Item n}
    (old : Proof Δ (ok k N table p b log labels tape y A₀ item)) :
    Proof Δ (ok k N table p b (put j i r g log) labels tape y A₀ item) :=
  retain (k := k) (N := N) (table := table) (p := p) (b := b) (log := log) (labels := labels)
    (tape := tape) (y := y) (A₀ := A₀) (r₀ := item) _ old

def installed (j : Nat) (pol : Program 3) (a tape : Term n) (i h : Nat)
    (lt : i < h) (cap : h ≤ j+1) :
    Proof Δ (recorded j pol a tape i h) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases same : i = h
    · subst h
      let g := SourceBudget.input (j+1) a
      have l := ticketAt (Δ := Δ) j pol a (book j g i) i .roofs tape (by omega)
      have r := ticketAt (Δ := Δ) j pol a (put j i .roofs g (book j g i)) i .collection tape (by omega)
      exact .conjIntro (continueAt j i .collection g l) r
    · have prev := ih (by omega) (by omega)
      let g := SourceBudget.input (j+1) a
      unfold recorded callbacks at prev
      dsimp only at prev
      exact .conjIntro
        (continueAt j h .collection g (continueAt j h .roofs g (.conjLeft prev)))
        (continueAt j h .collection g (continueAt j h .roofs g (.conjRight prev)))

end Journal
end Loaded
end SetBirth
end Outer
end Vault
end Cross

end Collection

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
