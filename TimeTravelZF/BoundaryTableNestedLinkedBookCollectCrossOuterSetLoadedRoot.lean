import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCombined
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
namespace Permit

set_option pp.maxSteps 230
set_option maxHeartbeats 610000

/-- Same entry checks as Records.ready, with the choice of destination
test explicit. The page, label and source checks remain in force. -/
def records (test : Program 1) (k : Nat) (init : Program 1) (emit decide scanner : Program 3)
    (a i table log shelf labels : Term n) :=
  let g := SourceBudget.input k a
  let pol := Controller.strategy k init emit decide
  let src := Batch.Mixed.now k pol g i
  Formula.conj (.conj (Inputs.passes (Batch.Mixed.check k pol) i g)
    (.conj (.eq (Labels.tape k init emit decide g i) labels)
      (.conj (.eq (size labels) (size src.log))
        (.conj (Transfer.Dest.sites test log)
          (SetLog.valid (header g).budget (snapshot k src.log src.board) labels log)))))
    (Records.holds k scanner a table src.log log shelf)

def checksFor (run reply : Program 3) (test : Program 1) (k : Nat) (im : Image) (a tape : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k (initAt k im) run reply
  let labels := Labels.initial k pol g
  let src := Batch.Mixed.now k pol g .zero
  let table := sourceTable k a
  let log := read g im.log
  let shelf := read g im.shelf
  let ctx := read g im.ctx
  let xs := read g im.xs
  let cs := read g im.cs
  Formula.conj (.eq ctx (contextAt k))
    (.conj (records test k (initAt k im) (Block.tickets k run) (Block.updatesAt reply)
      (rules k.pred) a .zero table log shelf labels)
    (.conj (Shelf.valid k (header g).budget table src.log src.board log (size log) Reindex.emptyFrame ctx xs cs)
    (.conj (Book.current k (initAt k im) run reply a .zero labels log shelf)
    (.conj (Tail.checks labels (snapshot k src.log src.board) ctx xs cs)
    (.conj (ArithmeticReturn.checks log shelf ctx xs cs)
      (Branch.guards k pol a .zero table log labels tape Reindex.emptyFrame shelf ctx xs cs))))))


def archiveFor (run reply : Program 3) (test : Program 1) (j : Nat) (d : SourceData) (a tape : Term n) :=
  let k := j+1
  let g := SourceBudget.input k a
  let im := image j d
  let pol := Block.policyAt k (initAt k im) run reply
  let src := Batch.Mixed.now k pol g .zero
  let labels := Labels.initial k pol g
  let log := read g d.log
  let shelf := read g d.shelf
  let table := sourceTable k a
  Formula.conj (records test k (initAt k im) (Block.tickets k run)
      (Block.updatesAt reply) (rules j) a .zero table log shelf labels)
    (.conj (Book.current k (initAt k im) run reply a .zero labels log shelf)
    (.conj (Deep.Saved.valid log shelf)
    (.conj (funds k labels tape (header g).budget src.log table log)
      (Vault.current k pol a .zero labels tape log shelf))))


def levelsFor (run reply : Program 3) (j : Nat) (d : SourceData) (a tape : Term n) :=
  let g := SourceBudget.input (j+1) a
  let pol := Block.policyAt (j+1) (initAt (j+1) (image j d)) run reply
  let src := Batch.Mixed.now (j+1) pol g .zero
  rootChecks j (header g).budget (sourceTable (j+1) a) src.log src.board
    (read g d.log) (Labels.initial (j+1) pol g) tape (fun i => (d.parts i).readAt g)

def checks (test : Program 1) (k : Nat) (im : Image) (a tape : Term n) :=
  checksFor (emitter k) (respond k im) test k im a tape

theorem original (k : Nat) (im : Image) (a tape : Term n) :
    checks Seal.Back.replayGate k im a tape = Loaded.checks k im a tape := rfl

variable {run reply : Program 3} {j₀ : Nat} {d₀ : SourceData} {test : Program 1}

def preparePositive (past : Proof Δ (archiveFor run reply test j₀ d₀ a tape))
    (slots : Proof Δ (levelsFor run reply j₀ d₀ a tape)) :
    Proof Δ (checksFor run reply test (j₀+1) (image j₀ d₀) a tape) := by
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
  unfold checksFor
  dsimp only [image]
  rw [readBase,readSingle,readSingle,val,cert]
  exact .conjIntro (.refl _) (.conjIntro (.conjLeft past)
    (.conjIntro (.conjLeft row) (.conjIntro (.conjLeft history)
    (.conjIntro (.conjLeft tree) (.conjIntro (.conjIntro (.conjLeft arithmetic) (.conjLeft evidence))
    (.conjIntro (.conjLeft money) (.conjIntro (.conjLeft reserve)
    (.conjIntro (.conjLeft (.conjRight reserve)) (.conjIntro (.conjRight (.conjRight reserve))
    (.conjIntro (.conjLeft tests) (.conjIntro (.conjRight tests)
    (.conjIntro (.conjRight guards) (.conjRight evidence)))))))))))))


def admitArchive (run reply : Program 3) (j : Nat) (a : Term n) :
    Proof Δ (archiveFor run reply (combined (j+1)) j (Journal.blueprint j) a Journal.blanks) := by
  let k := j+1
  let pol := Block.policyAt k (initAt k (Journal.startImage j)) run reply
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k pol g .zero
  have permit : Proof Δ (valid k (header g).budget (snapshot k src.log src.board)
      (Labels.initial k pol g) (read g (Journal.plan j).log)) := by
    rw [Journal.logEq]
    exact installAll j a (j+1) (Nat.le_refl _)
  have past := Journal.savedAll (Δ := Δ) j pol a Journal.blanks
  have saved := Proof.conjLeft past
  have more := Proof.conjRight past
  have files := Proof.conjRight saved
  exact .conjIntro (.conjIntro
    (.conjIntro (Inputs.empty _ _) (.conjIntro (Labels.startTape _ _ _ _ _)
      (.conjIntro (Labels.initializeSize _) permit)))
    (.conjIntro (.conjLeft more) (.conjLeft saved)))
    (.conjIntro (.conjLeft files) (.conjIntro (.conjRight files)
    (.conjIntro (Journal.paid j pol a) (.conjLeft (.conjRight more)))))

def rootFor (run reply : Program 3) (j : Nat) (a : Term n) :
    Proof Δ (checksFor run reply (combined (j+1)) (j+1) (Journal.startImage j) a Journal.blanks) := by
  let g := SourceBudget.input (j+1) a
  refine preparePositive (admitArchive run reply j a) ?_
  refine geometryRoot (r₀ := fun i => ((Journal.plan j).entries i).readAt g)
    (fun i _ => atSlot g j (Journal.plan j) i)
    (fun _ h => atStart _ _ (Nat.lt_succ_of_le h))
    (fun _ h => adjacentAtStart _ _ (Nat.succ_lt_succ h)) ?_
  intro i hi
  change Proof Δ (callbacks _ _ _ _ _ (read g (Journal.plan j).log) _ _
    _ (((Journal.plan j).entries i).readAt g))
  rw [Journal.logEq,Journal.responsesEq]
  exact Journal.installed _ _ _ _ _ _ (by omega) (Nat.le_refl _)

def root (j : Nat) (a : Term n) :
    Proof Δ (checks (combined (j+1)) (j+1) (Journal.startImage j) a Journal.blanks) :=
  rootFor _ _ j a

def rootInPRA (j : Nat) :
    Proof (n := 0) [] (.all (checks (combined (j+1)) (j+1) (Journal.startImage j) (.var 0) Journal.blanks)) :=
  .allIntro (root j _)

end Permit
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
