import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoaded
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
open Theory.Compile.TowerReplay (prepared)
open Theory.Compile (checkRefutationCut)

def emitter (k : Nat) :=
  Service.emitAt k (Call.requestAt k (Driver.dispatch k) (Driver.tailAt k (Start.command k)))
def answer (k : Nat) (im : Image) := replies (machine k (initAt k im))
def respond (k : Nat) (im : Image) :=
  Service.update k (Call.responseAt k (Driver.response k) (decision k (answer k im)))
def strategy (k : Nat) (im : Image) :=
  Block.policyAt k (initAt k im) (emitter k) (respond k im)

/-- The source cut for k+1 boundaries cites the book indexed by k.
At zero the unextended scanner suffices. -/
def contextAt : Nat → Term n
  | 0 => .zero
  | k+1 => Theory.Compile.base k

def scan (k : Nat) (im : Image)
    (ctxEq : Proof Δ (.eq (read (SourceBudget.input k a) im.ctx) (contextAt k)))
    (ok : Proof Δ (.eq (.unary (Theory.refute k) a) .one)) :
    Proof Δ (Selected.localSite k (rules k.pred) a (sourceTable k a) .zero (SourceBudget.tree k a)
      Reindex.emptyFrame (read (SourceBudget.input k a) im.ctx)
      (Batch.Mixed.now k (strategy k im) (SourceBudget.input k a) .zero)) := by
  have valid : Proof Δ (Theory.Compile.TowerReplay.ready k.pred (SourceBudget.tree k a)
      (contextAt k) .zero) := by
    cases k with
    | zero =>
      have root := Theory.Compile.refutationValid 0 ok
      exact .conjIntro (Thin.Books.admit 0 (.conjLeft root)) (.conjRight root)
    | succ j => exact prepared (checkRefutationCut j ok)
  exact Book.initialSite (strategy k im)
    ((mapTwo (TreeScan.checkAt (rules k.pred)) (.refl _) ctxEq).eqTrans (.conjLeft valid)) (.conjRight valid)

def branchWord (k : Nat) (im : Image) (a tape : Term n) :=
  let g := SourceBudget.input k a
  let labels := Labels.initial k (strategy k im) g
  Branch.pack .zero tape (Replay.pack .zero (SourceBudget.tree k a) (read g im.log)
    labels Reindex.emptyFrame (read g im.shelf) (read g im.ctx) (read g im.xs) (read g im.cs))

def checks (k : Nat) (im : Image) (a tape : Term n) :=
  let g := SourceBudget.input k a
  let pol := strategy k im
  let labels := Labels.initial k pol g
  let src := Batch.Mixed.now k pol g .zero
  let table := sourceTable k a
  let log := read g im.log
  let shelf := read g im.shelf
  let ctx := read g im.ctx
  let xs := read g im.xs
  let cs := read g im.cs
  Formula.conj (.eq ctx (contextAt k))
    (.conj (Records.ready k (initAt k im) (Block.tickets k (emitter k)) (Block.updatesAt (respond k im))
      (rules k.pred) a .zero table log shelf labels)
    (.conj (Shelf.valid k (header g).budget table src.log src.board log (size log) Reindex.emptyFrame ctx xs cs)
    (.conj (Book.current k (initAt k im) (emitter k) (respond k im) a .zero labels log shelf)
    (.conj (Tail.checks labels (snapshot k src.log src.board) ctx xs cs)
    (.conj (ArithmeticReturn.checks log shelf ctx xs cs)
      (Branch.guards k pol a .zero table log labels tape Reindex.emptyFrame shelf ctx xs cs))))))

def openAt (im : Image)
    (ok : Proof Δ (.eq (.unary (Theory.refute k) a) .one))
    (seeded : Proof Δ (checks k im a tape)) :
    Proof Δ (atBranch k (initAt k im) (Start.command k) (answer k im) (rules k.pred)
      a (sourceTable k a) (branchWord k im a tape)) := by
  have site := scan k im (.conjLeft seeded) ok
  have rows := Proof.conjRight seeded
  have shelf := Proof.conjRight rows
  have saved := Proof.conjRight shelf
  have physical := Proof.conjRight saved
  have deep := Proof.conjRight physical
  have q := initialQueue (Δ := Δ) k im (emitter k) (respond k im) a
  have top := Proof.refl (Δ := Δ) (branchWord k im a tape)
  refine Branch.change (leftField top).symmEq (leftField (rightField top)).symmEq (.refl _)
    (Branch.write (rightField (rightField top)) ?_ (.conjRight deep))
  exact .conjIntro (.conjLeft rows) (.conjIntro site (.conjIntro (.conjLeft shelf)
    (.conjIntro (.conjLeft saved) (.conjIntro (.conjLeft physical) (.conjIntro q (.conjLeft deep))))))

def legal (k : Nat) (im : Image) (a j : Term n) :=
  Answer.Queue.legal k (initAt k im) (Start.command k) (answer k im) a j

def prefixAtRoot (im : Image) (j : Term n)
    (ok : Proof Δ (.eq (.unary (Theory.refute k) a) .one))
    (seeded : Proof Δ (checks k im a tape)) :
    Proof Δ (legal k im a j) :=
  legalAt (openAt im ok seeded) j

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
