import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectReturnPlay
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
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace CounterReturn
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge chargeEdge)

def copiedFlag (P p : Term n) (eq : Proof Δ (.eq B (joined k N p b w)))
    (old : Proof Δ (reserve k N b w)) :
    Proof Δ (.eq (Ledger.flagAt (snapshot k P B) (Merge.image k (debit b) (rep w))) .one) := by
  let u := debit b
  let a := keyRecord k N b w
  let r := prior w
  let d := Return.marker k N p u
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjRight (LocalPair.pay (pairData old))))
  have amount : Proof Δ (.eq (Return.credit a) N) := Reserve.amount _ _ _ _
  have full := Merge.paidFields d a r (rep w) amount
  have extra := Return.old N p .zero .zero .one (.binary (Machine.upperEdges k) u .zero) hit
  have copied := Merge.fullCopy u extra full
  have cur := (mapTwo (Machine.ordinary k) eq (.refl _)).eqTrans copied
  exact Generate.leftField (Prefix.Check.ordinary (Supply.archive k P) (Paste.boundOf cur) cur)

def physicalEdge (P p : Term n) (eq : Proof Δ (.eq B (joined k N p b w)))
    (old : Proof Δ (reserve k N b w)) (hy : Proof Δ (inBoard k b y))
    (edge : Proof Δ (mem (down B) (pair y (Merge.image k (debit b) (rep w))))) :
    Proof Δ (boundedEdge (snapshot k P B) y (Merge.image k (debit b) (rep w))) := by
  let u := debit b
  let q := Travel.fields (keyRecord k N b w) (Return.marker k N p u) (keyRecord k N b w) (prior w) (rep w)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjRight (LocalPair.pay (pairData old))))
  have extra := Return.old N p .zero .zero .one (.binary (Machine.upperEdges k) u .zero) hit
  have len := (mapOne (Machine.width k) eq).eqTrans (Reserve.postWidth k u (Return.now k N p u) q).symmEq
  exact projectEdge P
    (replaceBound len.symmEq (.refl _) (Merge.leftBound (Return.now k N p u) q (Batch.chargedLive hy)))
    (replaceBound len.symmEq (.refl _) (Merge.rightBound u q (Paste.boundOf extra))) edge


def witnessAt (k : Nat) (P B b w y : Term n) :=
  let q := Merge.image k (debit b) (rep w)
  let s := snapshot k P B
  Formula.conj (boundedEdge s y q) (.eq (Ledger.flagAt s q) .one)

def witnessBelow (P : Term n)
    (eq : Proof Δ (.eq B (joined k N p b w)))
    (old : Proof Δ (reserve k N b w))
    (order : Proof Δ (Region.board k b))
    (hit : Proof Δ (boundedEdge (snapshot k p b) y (pt w (.numeral 3)))) :
    Proof Δ (witnessAt k P B b w y) := by
  have raw := unpackEdge hit
  have hj := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  have cap := Region.regionOfEdge order (.conjRight (.conjRight raw)) hj
  have edge := covers p old (.conjLeft raw) (.conjRight (.conjRight cap))
  have eq₀ := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))
  exact .conjIntro (physicalEdge P p eq old (.conjLeft raw) (changeMem eq₀ edge))
    (copiedFlag P p eq old)

end CounterReturn
end Collect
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
