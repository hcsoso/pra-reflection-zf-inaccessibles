import TimeTravelZF.BoundaryTableNestedLinkedOutput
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

namespace Prepare

/-- The selected denial already tests its current object slots against
the mask. Reflect that comparison to the receiver on both sides. -/
def denyScope (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (hit : Proof Δ (mem ctx (Exit.neg f))) :
    Proof Δ (Joint.inScope f f (Env.obj w) (Env.obj w)) := by
  have h := Shelf.fromContext old hit
  have eq := Proof.conjLeft (Proof.conjLeft h)
  have caller := Proof.conjLeft (Proof.conjRight h)
  have walk := Reverse.flipValid (Proof.conjRight (Proof.conjRight (Proof.conjRight caller)))
  have check := Proof.conjRight walk
  have masks := mapTwo (Lists.transform (.proj 1)) eq (Proof.refl (.one : Term n))
  exact Pass.bindings masks masks (Triple.combineScope check check)

def dropBinder (old : Proof Δ (.eq (Env.get (TreeScan.push .one (Joint.mask w)) (plus j .one)) .one)) :
    Proof Δ (Inputs.inRange w j) := by
  have succ : Proof Δ (.eq (plus j .one) (.unary .succ j)) :=
    (addSucc j .zero).eqTrans (mapOne .succ (addZero _))
  have strip := (mapTwo getDefault (Proof.refl (TreeScan.push .one (Joint.mask w))) succ).eqTrans
    (Env.next _ _ _)
  exact Joint.present (strip.symmEq.eqTrans old)

def edgeScope (old : Proof Δ (Joint.inScope
    (.unary TriggerKeys.insertKey (pair j (pair l c)))
    (.unary TriggerKeys.insertKey (pair j (pair l c))) w w)) :
    Proof Δ (DiagonalRead.accepts (size w) (joinCode 2 j l)) := by
  have opened := Relabel.recodeBoth (Support.Check.Origin.insertKey j l c).symmEq old
  have body := Pass.underObject opened Joint.probeOne
  have outer := Pass.underBoth body
  have inner := Pass.underBoth (Proof.conjRight outer)
  have first := pairElim (s := Joint.probe) (x := TreeScan.push .one (Joint.mask w))
    (y := TreeScan.push .one (Joint.mask w)) (a := plus j .one) (b := .zero)
    (c := plus j .one) (d := .zero) 2 (by decide) (Proof.conjLeft outer)
  have second := pairElim (s := Joint.probe) (x := TreeScan.push .one (Joint.mask w))
    (y := TreeScan.push .one (Joint.mask w)) (a := .zero) (b := plus l .one)
    (c := .zero) (d := plus l .one) 2 (by decide) (Proof.conjLeft inner)
  have left := dropBinder (Proof.conjLeft (Joint.forced (Proof.conjLeft first)))
  have right := dropBinder (Proof.conjLeft (Joint.forced (Proof.conjRight second)))
  exact DiagonalRead.certify (Joint.scopedPair 2 (by decide) left right left right)

def recoverScope (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx))
    (width : Proof Δ (WidthScan.valid x (size (Env.obj w)))) :
    Proof Δ (DiagonalRead.accepts (size (Env.obj w)) (joinCode 2 (firstArg x) (secondArg x))) := by
  have data := Source.scan en width
  exact edgeScope (denyScope old (.conjRight (.conjRight (.conjRight data))))

def scopeLaw (k : Nat) (scanner : Program 3) (N table p b log bound w ctx xs cs x : Term n) :=
  Formula.imp (Shelf.valid k N table p b log bound w ctx xs cs)
    (.imp (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)
    (.imp (WidthScan.valid x (size (Env.obj w)))
      (DiagonalRead.accepts (size (Env.obj w)) (joinCode 2 (firstArg x) (secondArg x)))))

def scopeInPRA (k : Nat) (scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (scopeLaw k scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (recoverScope
    (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

end Prepare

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
