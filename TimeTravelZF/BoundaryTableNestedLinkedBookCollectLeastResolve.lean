import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastAccept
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

namespace Service
namespace Least
open Shelf (liveTree returnedTree)
variable {fallback : Program 3}

def result (k : Nat) (A : Aux.F) (init : Program 1) (rest fallback : Program 3)
    (a i table log labels shelf ctx cs f hist : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Service.emitAt k rest) (Service.update k fallback)
  let dst := Batch.Mixed.now k pol g (.unary .succ i)
  let z := selectedKey ctx cs f
  let N := (header g).budget
  resolved k A labels N table dst.log dst.board log (size log) (note z)
    (ProofTree.Move.proofAt (liveTree k N ctx cs f)) (returnedTree k N ctx cs f)
    (savedXs z) (savedTrees shelf z) hist

def resolve (A : Aux.F) (hist : Term n)
    (h : Proof Δ (ArithmeticReturn.checkedAt k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs))
    (gate : let z := selectedKey ctx cs (TreeScan.argument x)
            Proof Δ (Ledger.Minimum.Gate.matchesRow A (Shelf.source z) (Annotation.frame (note z)) (savedCtx z))) :
    Proof Δ (result k A init rest fallback a i table log labels shelf ctx cs (TreeScan.argument x) hist) := by
  have pending := Proof.conjLeft h
  have landed := Proof.conjLeft pending
  have info := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed)))
  have rows := Proof.conjLeft (Proof.conjRight info)
  have sent := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight pending)))
  have front := Ledger.Minimum.Reply.front (Proof.conjRight (Proof.conjLeft (Proof.conjRight h)))
  exact accept A hist gate (.conjLeft sent)
    (.conjIntro (.conjRight sent) ((Deep.testEq _ _ _).symmEq.eqTrans front)) rows

def resolveLaw (k : Nat) (A : Aux.F) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs hist : Term n) :=
  let f := TreeScan.argument x
  let z := selectedKey ctx cs f
  Formula.imp (ArithmeticReturn.checkedAt k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs)
    (.imp (Ledger.Minimum.Gate.matchesRow A (Shelf.source z) (Annotation.frame (note z)) (savedCtx z))
      (result k A init rest fallback a i table log labels shelf ctx cs f hist))

def resolveInPRA (k : Nat) (A : Aux.F) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (resolveLaw k A init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (resolve A _ (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Least
end Service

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
