import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRight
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
namespace Check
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
open Path.Retain
open Left (policyAt)
open Reindex
open Left
open Support.Check.Origin (insMatrix colMatrix colHole label)



def negative (k : Nat) (src dst : Row n) (z x c : Term n) :=
  tree k (snapshot k dst.log dst.board) (positiveEnv x) (Exit.neg (Left.matrixAt z))
    (ProofTree.Move.proofAt (copiedTree k src z x c)) (refute k src z x c (positiveEnv x))

def restoreDenial
    (pages : Proof Δ (.eq dst.log src.log))
    (board : Proof Δ (.eq dst.board (destination k src z x).board))
    (cmp : Proof Δ (matched k src tape z x))
    (env : Proof Δ (.eq (positiveEnv x) (savedEnv k src tape x)))
    (old : Proof Δ (tree k (snapshot k src.log src.board) (Left.denyFrame z x)
      (Exit.neg (Left.matrixAt z)) (rhs (rhs x)) (rhs (lhs c)))) :
    Proof Δ (negative k src dst z x c) := by
  have moved := Transport.copyTree (pastAt k src x) (Left.physical k src.board (Left.payer z))
    (Left.physical k src.board (Left.marker x)) (Left.physical k (pastAt k src x) (Left.indexAt x)) (Left.indexAt x)
    (.unary .succ (Left.payer z)) old
  have aligned := Path.Retain.TagReturn.rebuildValid (k := packetGuard k) (t := .zero) (h := .zero) cmp moved
  have change : Proof Δ (.eq (refute k src z x c (positiveEnv x)) (refute k src z x c (savedEnv k src tape x))) :=
    mapTwo _ (.refl _) (mapTwo .pairCode (mapTwo .pairCode (.refl _) env) (.refl _))
  exact moveBoard (Paste.viewEq k pages board)
    (Parametric.changeCert change (Parametric.relabel env.symmEq (.refl _) (.refl _) aligned))

def insideLeft
    (safe : Proof Δ (Safe.insertion false N s labels (note z) (refAt (fst z))))
    (old : Proof Δ (tree k s (ProofTree.Context.resume (note z)) (source z) x c)) :
    Proof Δ (tree k s (Left.denyFrame z x) (Exit.neg (Left.matrixAt z)) (rhs (rhs x)) (rhs (lhs c))) := by
  have data := Proof.conjRight (Proof.conjRight safe)
  have same := Proof.conjLeft (Proof.conjLeft (Proof.conjRight data))
  have obj := Parametric.object (Parametric.relabel (.refl _) same (.refl _) old)
  have kids := Parametric.split (Proof.conjRight (Proof.conjRight obj))
  exact Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids))

def second (k : Nat) (policy : Program 3) (a i args certs f : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k policy g (.unary .succ i)
  let dst := Batch.Mixed.now k policy g (.unary .succ (.unary .succ i))
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  negative k src dst z x c

def secondReturn
    (call : Proof Δ (Call.activeCall k init (routeAt k other) rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3)))
    (history : Proof Δ (Bind.before k (policyAt k init (routeAt k other) rest alternate fallback)
      a i table log labels tape args certs f))
    (guardRows : Proof Δ (current k (policyAt k init (routeAt k other) rest alternate fallback) a i w args vals certs))
    (checkedRows : Proof Δ (ReserveCheck.current k (policyAt k init (routeAt k other) rest alternate fallback) a i w args vals certs)) :
    Proof Δ (second k (policyAt k init (routeAt k other) rest alternate fallback) a i args certs f) := by
  let g := SourceBudget.input k a
  let pol := policyAt k init (routeAt k other) rest alternate fallback
  let src := Batch.Mixed.now k pol g (.unary .succ i)
  have step := Left.transfer call zero test history checkedRows
  have ok := Proof.conjLeft step
  have openData := Proof.conjRight (Proof.conjLeft ok)
  have safe := Proof.conjLeft openData
  have ins := Proof.conjLeft call
  have rows := Proof.conjLeft (Proof.conjLeft ins)
  have deny := Proof.conjLeft (Proof.conjRight (Proof.conjRight ins))
  have raw := Nested.denial (Proof.conjLeft (Shelf.select rows deny))
  have data := Proof.conjRight (Proof.conjRight call)
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight data)) zero)
  have link := Proof.conjLeft (Proof.conjLeft pending)
  have point := restorePoint raw link safe
  have cmp := Left.align (src := src) safe point (Proof.conjRight openData)
  have state := Proof.conjLeft (Proof.conjRight ok)
  have eqs := Proof.conjRight (Proof.conjRight state)
  let z := selectedKey args certs f
  let x := ProofTree.Move.proofAt (liveTree k (header g).budget args certs f)
  let c := returnedTree k (header g).budget args certs f
  let dst := Batch.Mixed.now k pol g (.unary .succ (.unary .succ i))
  have info := Left.unpack (src := src) (z := z) (x := x) (c := c) (Proof.conjRight openData)
  have old := firstReturn call zero guardRows
  exact restoreDenial (src := src) (dst := dst) (z := z) (x := x) (c := c)
    (.conjLeft eqs) (.conjLeft (.conjRight eqs)) cmp (.conjLeft info) (insideLeft (z := z) safe old)

end Check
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
