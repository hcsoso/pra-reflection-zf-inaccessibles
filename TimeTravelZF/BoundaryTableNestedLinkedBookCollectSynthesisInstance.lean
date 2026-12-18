import TimeTravelZF.BoundaryTableNestedLinkedBookCollectSynthesisSplit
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
open Path.Retain
open Thin.Instance (given context trees value cert)

def atObject (old : Proof Δ (ready k N table p b log bound w ctx xs cs labels))
    (inside : Proof Δ (Inputs.inRange (Env.obj w) j))
    (hit : Proof Δ (mem ctx z)) (e : Proof Δ (.eq z (Inst.result f j))) :
    Proof Δ (guards labels (snapshot k p b) (Thin.Instance.cert w ctx xs cs z f j)) := by
  have tree := Join.align (Proof.conjLeft old) hit
  have ok := align old hit
  have dir := RebuildRows.startRestore inside e
  exact .conjIntro (.conjIntro
    (Ledger.Physical.object (Guarded.preserve (key := .zero) (Unary.physicalPolicy _) dir tree
      (.conjLeft (.conjLeft ok))))
    (TreeCheck.object (Guarded.preserve (key := labels) (Unary.labelPolicy _) dir tree
      (.conjRight (.conjLeft ok)))))
    (Deep.object (Guarded.preserve (key := .zero) (ArithmeticReturn.liftPolicy _) dir tree (.conjRight ok)))

def instanceLaw (k : Nat) (N table p b log bound w ctx xs cs labels x : Term n) :=
  let f := fst (TreeScan.argument x)
  let j := snd (TreeScan.argument x)
  let z := Exit.premise (lhs x)
  let C := Thin.Instance.context ctx f
  let X := TreeScan.push (Thin.Instance.value w ctx xs z j) xs
  let F := tagTerm 10 f
  Formula.imp (given k N table p b log bound w ctx xs cs x)
    (.imp (checks labels (snapshot k p b) ctx xs cs)
      (.imp (Deep.aligned ctx xs cs)
        (.conj (ready k N table p b log bound w C X (Thin.Instance.trees x w ctx xs cs) labels)
          (.conj (mem C (Exit.neg F)) (mem C F)))))

def instanceProof (N table p b log bound w ctx xs cs labels x : Term n) :
    Proof Δ (instanceLaw k N table p b log bound w ctx xs cs labels x) := by
  let P := given k N table p b log bound w ctx xs cs x
  let Q := checks labels (snapshot k p b) ctx xs cs
  let R := Deep.aligned ctx xs cs
  have h : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have chk : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have deep : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  have old : Proof (R :: Q :: P :: Δ) (ready k N table p b log bound w ctx xs cs labels) :=
    .conjIntro (.conjLeft h) (.conjIntro chk deep)
  have rows := Thin.Instance.instantiate h
  have src := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have info := Cert.Vault.instFacts (Proof.conjRight src)
  have slots := WidthScan.instanceAtPart (WidthScan.change (Proof.conjLeft info) (.refl _) (Proof.conjLeft src))
  have inside := replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) slots
  have prem := Proof.conjRight (Proof.conjRight info)
  have ok := atObject old inside (.conjLeft prem) (.conjRight prem)
  exact .impIntro (.impIntro (.impIntro (.conjIntro
    (.conjIntro (.conjRight rows)
      (.conjIntro (.conjIntro
        (Ledger.Physical.add (.conjLeft chk) (.conjLeft (.conjLeft ok)))
        (TreeCheck.add (.conjRight chk) (.conjRight (.conjLeft ok))))
        (Deep.add deep (.conjRight ok))))
    (.conjIntro (memTail _ (.conjLeft rows)) (memHead _ _)))))

def instanceInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (instanceLaw k (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact instanceProof _ _ _ _ _ _ _ _ _ _ _ _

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
