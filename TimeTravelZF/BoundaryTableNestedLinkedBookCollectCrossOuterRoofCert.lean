import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterDownResolve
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace Common
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)

/-- The two paths use the same new object slot. The old variables
are read one position farther into the extended environment. -/
def pathAt (edge : Proof Δ (boundedEdge s (Facts.pt w i) y)) :
    Proof Δ (Physical.ok s (Depth.atom (Env.extended false w y) (Multi.path i) x)) := by
  have succ : Proof Δ (.eq (plus i .one) (.unary .succ i)) :=
    (addSucc i .zero).eqTrans (mapOne .succ (addZero _))
  have env := Proof.conjLeft (Env.extendEq (Δ := Δ) false w y)
  have l := (mapTwo getDefault env succ).eqTrans (Env.next _ _ _)
  have r := (Env.readMap env .zero).eqTrans (Env.first _ _)
  exact Physical.leaf (q := 2) (by decide) (Physical.order (Paste.reindex l.symmEq r.symmEq edge))

def physical (left : Proof Δ (boundedEdge s (Facts.pt w i) (plus m .one)))
    (right : Proof Δ (boundedEdge s (Facts.pt w j) (plus m .one))) :
    Proof Δ (Physical.ok s (Depth.roofProof w i j m)) :=
  Physical.object (Ledger.Physical.combine (Physical.leaf (q := 3) (by decide)
    (Physical.other (by decide) (by decide) (by decide)))
    (Ledger.Physical.combine (pathAt left) (pathAt right)))

def roofTree (labels w i j : Term n) (top : Proof Δ (Facts.ceiling s (plus m .one))) :
    Proof Δ (TreeCheck.ok labels s (Depth.roofProof w i j m)) := by
  have e := Ledger.newPoint (Δ := Δ) w (plus m .one)
  have pos := replaceBound (.refl _) (mapOne .succ e.symmEq) (Proof.conjLeft top)
  have flag := (Proof.conjLeft (Ledger.reflex s e)).eqTrans (Proof.conjRight top)
  exact TreeCheck.object (TreeCheck.combine
    (TreeCheck.leaf (by decide) (.conjIntro (ProofTree.inactive (by decide)) <| .conjIntro (ProofTree.inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ (.conjIntro pos flag)))
        (.conjIntro (ProofTree.inactive (by decide)) (ProofTree.inactive (by decide))))))
    (TreeCheck.combine
      (TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
      (TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))))

def supply (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (self : Proof Δ (Travel.Agreement.agrees (snapshot k p b) (plus m .one) (plus m .one)))
    (top : Proof Δ (Facts.ceiling (snapshot k p b) (plus m .one)))
    (left : Proof Δ (boundedEdge (snapshot k p b) (Facts.pt w i) (plus m .one)))
    (right : Proof Δ (boundedEdge (snapshot k p b) (Facts.pt w j) (plus m .one))) :
    Proof Δ (Synthesis.ready k N table p b log bound w (TreeScan.push (Multi.commonTarget i j) ctx)
      (TreeScan.push (Multi.commonArg m) xs) (TreeScan.push (Depth.roofProof w i j m) cs) labels) := by
  have ch := Proof.conjLeft (Proof.conjRight state)
  exact .conjIntro (Shelf.insert (.conjLeft state) (Nested.packObject .zero .zero self
      (Nested.combine .zero (ArithmeticLeaf.leaf (j := 3) (by decide))
        (Nested.combine .zero (ArithmeticLeaf.leaf (j := 2) (by decide))
          (ArithmeticLeaf.leaf (j := 2) (by decide))))))
    (.conjIntro (.conjIntro (Physical.add (.conjLeft ch) (physical left right))
      (TreeCheck.add (.conjRight ch) (roofTree _ _ _ _ top)))
      (Deep.add (.conjRight (.conjRight state)) (Deep.roof _ _ _ _)))

def packet (G : TagReturn.Guard) (self : Proof Δ (Travel.Agreement.agrees s (plus m .one) (plus m .one))) :
    Proof Δ (Parametric.valid G.op N p s log w (Multi.commonTarget i j)
      (Multi.commonArg m) (Depth.roofProof w i j m)) :=
  TagReturn.packObject (k := G) .zero .zero self
    (TagReturn.combine (k := G) .zero (ArithmeticLeaf.packet G (by decide))
      (TagReturn.combine (k := G) .zero (ArithmeticLeaf.packet G (by decide))
        (ArithmeticLeaf.packet G (by decide))))

def mobileObject (body : Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s c)) :
    Proof Δ (MobilePair.Tree.ok k labels tape (size tape) s
      (TreeScan.node (Cert.header (tagTerm 10 f) x w .zero) c .zero)) :=
  MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := 10) (j := 1) (by decide))
    (.conjIntro (ProofTree.inactive (by decide)) (.conjIntro
      (.impIntro (PRA.under _ body)) (ProofTree.inactive (by decide)))))

def protect (old : Proof Δ (Vault.checked k labels tape s w ctx xs cs))
    (self : Proof Δ (Travel.Agreement.agrees s (plus m .one) (plus m .one))) :
    Proof Δ (Vault.checked k labels tape s w (TreeScan.push (Multi.commonTarget i j) ctx)
      (TreeScan.push (Multi.commonArg m) xs) (TreeScan.push (Depth.roofProof w i j m) cs)) :=
  Vault.includeHead old
    (mobileObject (DownLeaf.mobilePair (DownLeaf.mobileAtom (j := 3) (by decide) (by decide))
      (DownLeaf.mobilePair (DownLeaf.mobileAtom (j := 2) (by decide) (by decide))
        (DownLeaf.mobileAtom (j := 2) (by decide) (by decide)))))
    (packet Left.ReserveCheck.packetGuard self) (packet (Check.packetGuard k) self)

end Common
end Numeric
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
