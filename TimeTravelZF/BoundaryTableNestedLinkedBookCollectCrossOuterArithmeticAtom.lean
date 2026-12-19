import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterArithmeticFacts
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
namespace ArithmeticLeaf
open Ledger
open Path.Retain
open Library.Encode (ident)
variable {aa bb : Aux.Num} {eqn : Aux.Equation}

def leaf {j : Nat} (lt : j < 8) :
    Proof Δ (Nested.tree k N table p b s log bound w (tagTerm j f) x (atom w (tagTerm j f) x)) :=
  Parametric.make (.conjIntro (Nested.positive (by omega)) (.conjIntro (ProofTree.inactive (by omega))
    (.conjIntro (ProofTree.inactive (by omega)) (ProofTree.inactive (by omega)))))

def packet (G : TagReturn.Guard) {j : Nat} (lt : j < 8) :
    Proof Δ (Parametric.valid G.op N p s log w (tagTerm j f) x (atom w (tagTerm j f) x)) :=
  Parametric.make (.conjIntro (G.positive (by omega)) (.conjIntro (ProofTree.inactive (by omega))
    (.conjIntro (ProofTree.inactive (by omega)) (ProofTree.inactive (by omega)))))

def extend {j : Nat} (small : j < 8) (lo : 5 ≤ j)
    (old : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (rows : Proof Δ (TreeCheck.ok labels (snapshot k p b) (atom w (tagTerm j f) x)))
    (deep : Proof Δ (Deep.ok (atom w (tagTerm j f) x))) :
    let d := tagTerm j f
    Proof Δ (Synthesis.ready k N table p b log bound w
      (TreeScan.push d ctx) (TreeScan.push x xs) (TreeScan.push (atom w d x) cs) labels) := by
  have tail := Proof.conjRight old
  have chk := Proof.conjLeft tail
  exact .conjIntro (Shelf.insert (.conjLeft old) (leaf small))
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft chk) (Ledger.Physical.leaf (by omega)
        (Ledger.Physical.other (by omega) (by omega) (by omega))))
      (TreeCheck.add (.conjRight chk) rows)) (Deep.add (.conjRight tail) deep))

def protect {j : Nat} (small : j < 8) (lo : 5 ≤ j)
    (old : Proof Δ (Vault.checked k labels tape s w ctx xs cs)) :
    let d := tagTerm j f
    Proof Δ (Vault.checked k labels tape s w (TreeScan.push d ctx)
      (TreeScan.push x xs) (TreeScan.push (atom w d x) cs)) :=
  Vault.includeHead old
    (MobilePair.Tree.make _ _ (.conjIntro (ProofTree.inactive (i := j) (j := 1) (by omega))
      (.conjIntro (ProofTree.inactive (by omega)) (.conjIntro
        (ProofTree.inactive (by omega)) (ProofTree.inactive (by omega))))))
    (packet Left.ReserveCheck.packetGuard small) (packet (Check.packetGuard k) small)

def calcChecks (old : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (ok : eqn.check Γ aa bb = true) :
    let d := joinCode 6 (val (num aa)) (val (num bb))
    Proof Δ (Synthesis.ready k N table p b log bound w
      (TreeScan.push d ctx) (TreeScan.push Calc.unit xs) (TreeScan.push (atom w d Calc.unit) cs) labels) :=
  extend (j := 6) (by decide) (by decide) old
    (TreeCheck.leaf (by decide) (TreeCheck.other (by decide) (by decide) (by decide) (by decide) (by decide)))
    (calculation old same ok)

def rowChecks (old : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (same : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (hit : Proof Δ (mem ctx (joinCode 5 (val (num aa)) d)))
    (ok : eqn.check Γ aa bb = true) :
    let f := joinCode 5 (val (num bb)) d
    let v := Inputs.pick ctx xs (joinCode 5 (val (num aa)) d)
    Proof Δ (Synthesis.ready k N table p b log bound w
      (TreeScan.push f ctx) (TreeScan.push v xs) (TreeScan.push (atom w f v) cs) labels) :=
  extend (j := 5) (by decide) (by decide) old (rowEq old same hit ok) Deep.rowLeaf

end ArithmeticLeaf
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
