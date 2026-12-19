import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGapResolve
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
namespace DownLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)
open Theory.Compile.TowerReplay (rules)
open Path.Retain

def bankAt (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (hit : Proof Δ (mem ctx (tagTerm 4 f))) :
    Proof Δ (Facts.supply labels (snapshot k p b) (Facts.pt w f)) := by
  have data := Shelf.select (Proof.conjLeft state) hit
  have eq := (Proof.conjLeft (Proof.conjRight data)).symmEq
  have good := Proof.conjRight (Proof.conjLeft (Proof.conjRight state))
  have root := Proof.conjLeft (Unary.readTree (Proof.conjLeft data) (TreeCheck.select good hit))
  have h := Proof.impElim (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight root)))) (headEq _ _)
  have pt := mapTwo getDefault eq (tailEq (.numeral 4) f)
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ pt) (.conjLeft h))
    (Ledger.moveTag (Ledger.reflex _ pt) (.conjRight h))

def bankValue (x : Term n) := tagTerm 4 (pair (Depth.Row.level x) (Depth.Row.chain x))
def downValue (x : Term n) :=
  tagTerm 4 (pair (Depth.Row.level x) (evidencePair (tagTerm 0 .zero) (Depth.Row.chain x)))

def bankAnswer (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (top : Proof Δ (mem ctx (tagTerm 4 d))) (hit : Proof Δ (mem ctx (joinCode 1 f d))) :
    let x := Inputs.pick ctx xs (joinCode 1 f d)
    let out := tagTerm 11 (Depth.Row.atZero f)
    Proof Δ (Synthesis.ready k N table p b log bound w (TreeScan.push out ctx)
      (TreeScan.push (bankValue x) xs) (TreeScan.push (Depth.Row.bankTree w f x) cs) labels) := by
  have ch := Proof.conjLeft (Proof.conjRight state)
  have h := Member.bankRead (.conjRight (bankAt state top)) (GraphLeaf.memberAt state hit)
  exact .conjIntro (Shelf.insert (.conjLeft state)
      (Nested.packNumber .zero .zero (ArithmeticLeaf.leaf (j := 5) (by decide))))
    (.conjIntro (.conjIntro
      (Physical.add (.conjLeft ch) (Physical.number (Physical.leaf (q := 5) (by decide)
        (Physical.other (by decide) (by decide) (by decide)))))
      (TreeCheck.add (.conjRight ch) (Ledger.bankTree h)))
      (Deep.add (.conjRight (.conjRight state)) (Deep.readBank _ _ _)))

def downAnswer {aa : Aux.Num} (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (top : Proof Δ (mem ctx (joinCode 5 (val (num aa)) d))) (hit : Proof Δ (mem ctx (joinCode 1 f d))) :
    let x := Inputs.pick ctx xs (joinCode 1 f d)
    let out := tagTerm 11 (joinCode 9 (Depth.Row.below (val (num aa))) (Depth.Row.atZero f))
    Proof Δ (Synthesis.ready k N table p b log bound w (TreeScan.push out ctx)
      (TreeScan.push (downValue x) xs) (TreeScan.push (Depth.Row.downTree w f (val (num aa)) x) cs) labels) := by
  have ch := Proof.conjLeft (Proof.conjRight state)
  have h := Member.rowRead (Subject.tag (rowFact state top)) (GraphLeaf.memberAt state hit)
  exact .conjIntro (Shelf.insert (.conjLeft state)
      (Nested.packNumber .zero .zero (Nested.combine .zero
        (ArithmeticLeaf.leaf (j := 7) (by decide)) (ArithmeticLeaf.leaf (j := 5) (by decide)))))
    (.conjIntro (.conjIntro
      (Physical.add (.conjLeft ch) (Physical.number (Ledger.Physical.combine
        (Physical.leaf (q := 7) (by decide) (Physical.other (by decide) (by decide) (by decide)))
        (Physical.leaf (q := 5) (by decide) (Physical.other (by decide) (by decide) (by decide))))))
      (TreeCheck.add (.conjRight ch) (Ledger.downTree _ (.conjLeft h))))
      (Deep.add (.conjRight (.conjRight state)) (Deep.readDown _ (.conjRight h))))

end DownLeaf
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
