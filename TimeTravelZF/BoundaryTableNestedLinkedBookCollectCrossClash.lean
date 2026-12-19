import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossExtract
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
namespace Answer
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


def roofImage (k : Nat) (b w : Term n) := image k (debit b) (rep w)

def yesTree (k : Nat) (b t x c : Term n) :=
  let w := Annotation.frame t
  let y := witnessAt x
  let u := lhs x
  let j := roofImage k b w
  Seal.Back.combinedTree (recipient k b w u) y (matrix w) (member j) (matrixValue x)
    (movedMatrix k b t u y (matrixValue x) (matrixCert c))

def noTree (k : Nat) (N p b t x c : Term n) :=
  refutation k N p b t (lhs x) (denialCert c)

def conclusion (t : Term n) := target (matrix (Annotation.frame t))
def formulas (t : Term n) := Service.Least.two (conclusion t) (Exit.neg (conclusion t))
def proofs (k : Nat) (N p b t x c : Term n) :=
  Service.Least.two (yesTree k b t x c) (noTree k N p b t x c)

def arguments (k : Nat) (N p b t x c : Term n) :=
  let w := Annotation.frame t
  let yes := positiveValue (witnessAt x) (roofImage k b w) (matrixValue x)
  let no := ProofTree.Move.proofAt (copyAt k N p b w (denialCert c))
  Service.Least.two yes no

def clash (k : Nat) (N table p b log labels tape t x c P B : Term n) :=
  let w := Annotation.frame t
  let v := recipient k b w (lhs x)
  let L := snoc labels .zero
  let T := snoc tape .zero
  Formula.conj (Synthesis.ready k N table P B log (size log) v (formulas t)
      (arguments k N p b t x c) (proofs k N p b t x c) L)
    (MobilePair.Tree.ok k L T (size T) (snapshot k P B) (yesTree k b t x c))

def combineAt
    (pages : Proof Δ (.eq P (savedPage p (debit b))))
    (boardEq : Proof Δ (.eq B (joined k N p b (Annotation.frame t))))
    (id : Proof Δ (Identity.coherent k B))
    (diag : Proof Δ (Color.Checked.state (snapshot k P B)))
    (sync : Proof Δ (Ledger.Stay.synced labels (snapshot k p b)))
    (old : Proof Δ (saved k N b (Annotation.frame t)))
    (safe : Proof Δ (Safe.collection N (snapshot k p b) t r))
    (cmp : Proof Δ (relationAt k N p b t (lhs x) (witnessAt x)))
    (rel : Proof Δ (denialMatch k N p b t (lhs x)))
    (hy : Proof Δ (inBoard k b (witnessAt x)))
    (edge : Proof Δ (mem (down B) (pair (witnessAt x) (roofImage k b (Annotation.frame t)))))
    (trees : Proof Δ (evidence k N table p b log labels tape t x c)) :
    Proof Δ (clash k N table p b log labels tape t x c P B) := by
  have flag := copiedFlag P p boardEq old
  have arrow := physicalEdge P p boardEq old hy edge
  have self := Color.Checked.read (Proof.conjRight diag) (Proof.conjLeft arrow)
  have yes := build self arrow flag (restoreMatrix pages boardEq id cmp sync (.conjLeft trees))
  have no := copyDenial (snoc labels .zero) safe rel pages boardEq (.conjRight trees)
  exact .conjIntro (Service.Least.clashRows (.conjLeft yes) no) (.conjRight yes)

def paired (k : Nat) (pol : Program 3) (a i table log labels tape args certs f : Term n) :=
  let g := SourceBudget.input k a
  let N := (header g).budget
  let m := Term.unary .succ i
  let src := Batch.Mixed.now k pol g m
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 m)
  let t := note (selectedKey args certs f)
  let x := ProofTree.Move.proofAt (liveTree k N args certs f)
  let c := returnedTree k N args certs f
  clash k N table src.log src.board log labels tape t x c dst.log dst.board

def pairAt
    (done : Proof Δ (Driver.completed k policy a i (selectedKey args certs f)))
    (exposed : Proof Δ (opened k policy a i table log labels args certs f))
    (data : Proof Δ (inputs k policy a i table log labels tape args certs f)) :
    Proof Δ (paired k policy a i table log labels tape args certs f) := by
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g (.unary .succ i)
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  have ready := Proof.conjLeft done
  have link := Proof.conjLeft ready
  have old := land link (Proof.conjLeft (Proof.conjRight ready))
  have reached := Proof.conjRight done
  have fields := Proof.conjRight (Proof.conjRight reached)
  have pass := Proof.conjLeft link
  have ids := Proof.conjRight (Proof.conjLeft (Batch.Mixed.reached pass))
  have sync := syncSaved (Proof.conjLeft (Proof.conjRight data)) (Clocked.reached pass) (Proof.conjLeft ids)
  have id := Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjLeft (Proof.conjRight reached))))
  have cmps := both done exposed
  have hit := Proof.conjLeft (reach .zero done exposed)
  have liveY : Proof Δ (inBoard k src.board (witnessAt x)) :=
    replaceBound (Prefix.Check.countEq (archive k src.log) k src.board) (.refl _)
      (Proof.conjLeft (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight exposed)))))
  exact combineAt (.conjLeft fields) (.conjLeft (.conjRight fields)) id (Left.checked (.conjLeft reached))
    sync old (.conjLeft exposed) (.conjLeft cmps) (.conjRight cmps) liveY hit (.conjRight (.conjRight data))

end Answer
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
