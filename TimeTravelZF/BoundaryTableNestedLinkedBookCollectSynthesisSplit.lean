import TimeTravelZF.BoundaryTableNestedLinkedBookCollectSynthesis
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

namespace Synthesis

def ready (k : Nat) (N table p b log bound w ctx xs cs labels : Term n) :=
  Formula.conj (Shelf.valid k N table p b log bound w ctx xs cs)
    (.conj (checks labels (snapshot k p b) ctx xs cs) (Deep.aligned ctx xs cs))

def align (old : Proof Δ (ready k N table p b log bound w ctx xs cs labels))
    (hit : Proof Δ (mem ctx f)) :
    Proof Δ (guards labels (snapshot k p b) (Join.aligned w ctx xs cs f)) := by
  have pos := Shelf.select (Proof.conjLeft old) hit
  have chk := Proof.conjLeft (Proof.conjRight old)
  exact reframe (.conjRight pos) (.conjLeft pos) (.conjIntro
    (.conjIntro (Ledger.Physical.select (.conjLeft chk) hit)
      (TreeCheck.select (.conjRight chk) hit))
    (Deep.select (.conjRight (.conjRight old)) hit))

def assemble (old : Proof Δ (ready k N table p b log bound w ctx xs cs labels))
    (ha : Proof Δ (mem ctx a)) (hd : Proof Δ (mem ctx d)) :
    Proof Δ (ready k N table p b log bound w (Join.context ctx a d)
      (Join.values ctx xs a d) (Join.trees w ctx xs cs a d) labels) := by
  have chk := Proof.conjLeft (Proof.conjRight old)
  have ok : Proof Δ (guards labels (snapshot k p b) (Join.cert w ctx xs cs a d)) :=
    combine (align old ha) (align old hd)
  exact .conjIntro (Join.assemble (.conjLeft old) ha hd)
    (.conjIntro (.conjIntro
      (Ledger.Physical.add (.conjLeft chk) (.conjLeft (.conjLeft ok)))
      (TreeCheck.add (.conjRight chk) (.conjRight (.conjLeft ok))))
      (Deep.add (.conjRight (.conjRight old)) (.conjRight ok)))

def splitLaw (k : Nat) (scanner : Program 3)
    (N table p b log bound w ctx xs cs labels x : Term n) :=
  let a := fst (TreeScan.argument x)
  let d := snd (TreeScan.argument x)
  let C := Join.context ctx a d
  let f := targetJoin a d
  Formula.imp (ready k N table p b log bound w ctx xs cs labels)
    (.imp (TreeScan.enabled splitRule scanner x ctx)
      (.conj (ready k N table p b log bound w C (Join.values ctx xs a d) (Join.trees w ctx xs cs a d) labels)
        (.conj (mem C (Exit.neg f)) (mem C f))))

def splitProof (N table p b log bound w ctx xs cs labels x : Term n) :
    Proof Δ (splitLaw k scanner N table p b log bound w ctx xs cs labels x) := by
  let P := ready k N table p b log bound w ctx xs cs labels
  let Q := TreeScan.enabled splitRule scanner x ctx
  have old : Proof (Q :: P :: Δ) P := .logical (.premise (.succ .zero))
  have en : Proof (Q :: P :: Δ) Q := .logical (.premise .zero)
  have hits := Proof.conjRight (terminalElim en)
  exact .impIntro (.impIntro (.conjIntro
    (assemble old (Links.memberBridge (.conjLeft hits)) (Links.memberBridge (.conjLeft (.conjRight hits))))
    (.conjIntro (memTail _ (Links.memberBridge (.conjRight (.conjRight hits)))) (memHead _ _))))

def splitInPRA (k : Nat) (scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (splitLaw k scanner (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact splitProof _ _ _ _ _ _ _ _ _ _ _ _

end Synthesis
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
