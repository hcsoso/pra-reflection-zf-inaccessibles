import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetRequests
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

namespace Start

def blanks {q : Program 2} (d : Nat) (row : Proof Δ (Entries.valid q s .zero)) :
    Proof Δ (Entries.allAt q (padLabels .zero d) s) := by
  induction d with
  | zero => exact Entries.nil _ _
  | succ d ih => exact Entries.append ih row

def reserves (k d : Nat) :
    Proof Δ (.conj (Left.ReserveCheck.Tape.valid (padLabels .zero d))
      (Check.Cells.valid (Check.packetGuard k) (padLabels .zero d))) := by
  induction d with
  | zero => exact .conjIntro Left.ReserveCheck.Tape.empty Check.Cells.empty
  | succ d ih =>
    exact .conjIntro (Left.ReserveCheck.Tape.blank (.conjLeft ih)) (Check.Cells.blank (.conjRight ih))

def tagSize (d : Nat) :
    Proof Δ (.eq (size (BankSeed.pad BankSeed.labels d)) (Ordinary.bump d BankSeed.three)) := by
  induction d with
  | zero => exact BankSeed.length
  | succ d ih => exact (Target.appendSize _ _).eqTrans (mapOne .succ ih)

def tapeSize (k : Nat) (policy : Program 3) (a : Term n) :
    let r := Batch.Mixed.now k policy (SourceBudget.input k a) .zero
    Proof Δ (.eq (size (padLabels .zero 7)) (size r.log)) := by
  have bound := Proof.conjLeft (Labels.BankTrace.alignedAtStart (Δ := Δ) k policy a)
  have seven := Labels.padded (Δ := Δ) (labels := .zero) (p := .zero) 7 (.refl _)
  have count (d : Nat) : Proof Δ (.eq (Ordinary.bump d (size .zero)) (.numeral d)) := by
    induction d with
    | zero => exact sizeNil
    | succ d ih => exact mapOne .succ ih
  exact (seven.eqTrans (count 7)).eqTrans (bound.eqTrans (tagSize 4)).symmEq

def emptyGuards (k : Nat) (policy : Program 3) (a table labels w : Term n) :
    Proof Δ (Branch.guards k policy a .zero table .zero labels (padLabels .zero 7)
      w .zero .zero .zero .zero) := by
  let g := SourceBudget.input k a
  let r := Batch.Mixed.now k policy g .zero
  let T := padLabels (n := n) .zero 7
  have bank : Proof Δ (MobilePair.Bank.valid k labels T (header g).budget r.log table .zero) :=
    blanks 7 (MobilePair.Bank.encode (MobilePair.Bank.blankRow _ _ _ _ _ _ _))
  have matched : Proof Δ (Seal.Match.valid labels T (header g).budget) :=
    blanks 7 (Seal.Match.emptyRow _ _)
  have dual := reserves (Δ := Δ) k 7
  have rows : Proof Δ (Vault.checked k labels T (snapshot k r.log r.board) w .zero .zero .zero) :=
    .conjIntro (Inputs.initial _ _)
      (.conjIntro (Left.ReserveCheck.empty _ _) (Check.empty _ _ _))
  exact .conjIntro Credit.start (.conjIntro (tapeSize k policy a)
    (.conjIntro bank (.conjIntro matched (.conjIntro (.conjLeft dual) (.conjIntro (.conjRight dual)
      (.conjIntro (Vault.Scan.empty _ _ _ _) rows))))))

def initialWord (k : Nat) (rest fallback : Program 3) (a : Term n) :=
  let pol := Driver.policyFor k (Book.initCode k) rest (decision k fallback)
  let labels := Labels.initial k pol (SourceBudget.input k a)
  Branch.pack .zero (padLabels .zero 7)
    (Replay.pack .zero (SourceBudget.tree k a) .zero labels Reindex.emptyFrame .zero .zero .zero .zero)

def start (rest fallback : Program 3)
    (proof : Proof Δ (TreeScan.provesAt scanner (SourceBudget.tree k a) .zero))
    (widthOk : Proof Δ (WidthScan.valid (SourceBudget.tree k a) .zero)) :
    Proof Δ (atBranch k (Book.initCode k) rest fallback scanner a (sourceTable k a)
      (initialWord k rest fallback a)) := by
  let emit := Service.emitAt k (Call.requestAt k (Driver.dispatch k) (Driver.tailAt k rest))
  let reply := Service.update k (Call.responseAt k (Driver.response k) (decision k fallback))
  let pol := Block.policyAt k (Book.initCode k) emit reply
  have old := Book.openEmpty emit reply proof widthOk
  have active := Replay.enter old ArithmeticReturn.seed
  have guards := emptyGuards (Δ := Δ) k pol a (sourceTable k a)
    (Labels.initial k pol (SourceBudget.input k a)) Reindex.emptyFrame
  have top := Proof.refl (Δ := Δ) (initialWord k rest fallback a)
  exact Branch.change (leftField top).symmEq (leftField (rightField top)).symmEq (.refl _)
    (Branch.write (rightField (rightField top)) active guards)

def command (k : Nat) := tickets (LeastLeaf.chain k (.zero 3))
def reply (k : Nat) := replies (machine k (Book.initCode k))
def legal (k : Nat) (a j : Term n) := Answer.Queue.legal k (Book.initCode k) (command k) (reply k) a j

def zf (j : Term n) (ok : Proof Δ (.eq (.unary (Theory.refute 0) a) .one)) :
    Proof Δ (legal 0 a j) := by
  have good := Theory.Compile.refutationValid 0 ok
  have old := start (k := 0) (a := a) (command 0) (reply 0) (Thin.Books.admit 0 (.conjLeft good)) (.conjRight good)
  exact legalAt old j

def zfInPRA : Proof (n := 0) [] (.all (.all
    (.imp (.eq (.unary (Theory.refute 0) (.var 1)) .one) (legal 0 (.var 1) (.var 0))))) :=
  .allIntro (.allIntro (.impIntro (zf _ assumeEq)))

end Start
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
