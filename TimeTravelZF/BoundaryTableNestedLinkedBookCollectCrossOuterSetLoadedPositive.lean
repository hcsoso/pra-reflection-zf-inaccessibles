import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedImage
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

/-- For a positive boundary count, the only nonempty context at entry
is the one formula built from the supplied permanent levels. -/
def archive (j : Nat) (d : SourceData) (a tape : Term n) :=
  let k := j+1
  let g := SourceBudget.input k a
  let im := image j d
  let pol := strategy k im
  let src := Batch.Mixed.now k pol g .zero
  let labels := Labels.initial k pol g
  let log := read g d.log
  let shelf := read g d.shelf
  let table := sourceTable k a
  Formula.conj (Records.ready k (initAt k im) (Block.tickets k (emitter k))
      (Block.updatesAt (respond k im)) (rules j) a .zero table log shelf labels)
    (.conj (Book.current k (initAt k im) (emitter k) (respond k im) a .zero labels log shelf)
    (.conj (Deep.Saved.valid log shelf)
    (.conj (funds k labels tape (header g).budget src.log table log)
      (Vault.current k pol a .zero labels tape log shelf))))

def levels (j : Nat) (d : SourceData) (a tape : Term n) :=
  let g := SourceBudget.input (j+1) a
  let pol := strategy (j+1) (image j d)
  let src := Batch.Mixed.now (j+1) pol g .zero
  rootChecks j (header g).budget (sourceTable (j+1) a) src.log src.board
    (read g d.log) (Labels.initial (j+1) pol g) tape (fun i => (d.parts i).readAt g)

variable {j₀ : Nat} {d₀ : SourceData}

def preparePositive (past : Proof Δ (archive j₀ d₀ a tape))
    (slots : Proof Δ (levels j₀ d₀ a tape)) :
    Proof Δ (checks (j₀+1) (image j₀ d₀) a tape) := by
  let g := SourceBudget.input (j₀+1) a
  have val := congrArg Item.value (readRootItem g j₀ d₀.parts)
  have cert := congrArg Item.cert (readRootItem g j₀ d₀.parts)
  simp only [Item.readAt] at val cert
  have row := singleton (certifyRoot slots)
  have tree := Proof.conjRight row
  have evidence := Proof.conjRight tree
  have history := Proof.conjRight past
  have arithmetic := Proof.conjRight history
  have guards := Proof.conjRight arithmetic
  have money := Proof.conjLeft guards
  have reserve := Proof.conjLeft (Proof.conjRight money)
  have tests := Proof.conjRight (Proof.conjRight money)
  unfold checks
  dsimp only [image]
  rw [readBase,readSingle,readSingle,val,cert]
  exact .conjIntro (.refl _) (.conjIntro (.conjLeft past)
    (.conjIntro (.conjLeft row) (.conjIntro (.conjLeft history)
    (.conjIntro (.conjLeft tree) (.conjIntro (.conjIntro (.conjLeft arithmetic) (.conjLeft evidence))
    (.conjIntro (.conjLeft money) (.conjIntro (.conjLeft reserve)
    (.conjIntro (.conjLeft (.conjRight reserve)) (.conjIntro (.conjRight (.conjRight reserve))
    (.conjIntro (.conjLeft tests) (.conjIntro (.conjRight tests)
    (.conjIntro (.conjRight guards) (.conjRight evidence)))))))))))))

def obligations (j : Nat) (d : SourceData) (tape : Term 2) :=
  Proof [Formula.eq (.unary (Theory.refute (j+1)) (.var 1)) .one]
    (.conj (archive j d (.var 1) tape) (levels j d (.var 1) tape))

def seedPositive {cells : Term 2} (h : obligations j₀ d₀ cells) :
    SeedProof (j₀+1) (image j₀ d₀) cells :=
  preparePositive (.conjLeft h) (.conjRight h)

def prefixesPositive {cells : Term 2} (h : obligations j₀ d₀ cells) :
    Proof [] (data (j₀+1) (image j₀ d₀)).allFrames :=
  allPrefixes (seedPositive h)

def consistentPositive {cells : Term 2} (h : obligations j₀ d₀ cells) :
    Proof [] (.imp (stopping (j₀+1) (image j₀ d₀)) (Theory.consistency (j₀+1))) :=
  sound (seedPositive h)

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
