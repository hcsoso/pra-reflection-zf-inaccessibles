import TimeTravelZF.BoundaryTableNestedLinkedBookCollectArithmeticSave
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

namespace ArithmeticReturn
variable {fallback : Program 3}

def ordinary {next : Term n}
    (pre : Proof Δ (live k init (Returning.emitAt k rest) decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled clashRule scanner x ctx))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs (TreeScan.argument x))))))
    (old : Proof Δ (checks log shelf ctx xs cs)) :
    Proof Δ (restored k (header (SourceBudget.input k a)).budget log shelf ctx cs (TreeScan.argument x)) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init (Returning.emitAt k rest) decide
  have landed := Returning.clash pre en nz
  have matched := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight landed))))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft pre)))
  have hits := Proof.conjRight (clashElim en)
  exact deliver (policy := pol) (g := g) (i := i) rows old
    (Links.memberBridge (.conjRight hits)) (Links.memberBridge (.conjLeft hits)) (.conjLeft landed) matched

def progressLaw (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let f := TreeScan.argument x
  let key := Annotation.left (note (selectedKey ctx cs f))
  let N := (header (SourceBudget.input k a)).budget
  let ordinary := Returning.resumed k init (switchAt 9 (Controller.liftCommand k (Schedule.Transfer.issue k)) rest)
    (switchAt 9 (Dispatch.nextTag 8) fallback) scanner a i table log labels shelf ctx cs f
  Formula.imp (live k init (Service.emitAt k rest) (Service.update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled clashRule scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Book.passedAt k init (Service.emitAt k rest) (Service.update k fallback) a (.unary .succ i))
        (.conj (restored k N log shelf ctx cs f)
          (.conj (.imp (.eq key .zero) (checkedAt k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs))
            (.imp (nonzeroTerm key) ordinary))))))

def progressProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (progressLaw k init rest fallback scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init (Service.emitAt k rest) (Service.update k fallback) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled clashRule scanner x ctx
  let R := checks log shelf ctx xs cs
  let key := Annotation.left (note (selectedKey ctx cs (TreeScan.argument x)))
  let A := Formula.eq key .zero
  have h : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have en : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have ok : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  have zero := receive (PRA.under A h) (PRA.under A en) assumeEq (PRA.under A ok)
  have nz : Proof (A.neg :: R :: Q :: P :: Δ) A.neg := .logical (.premise .zero)
  have pos := ordinary (PRA.under A.neg h) (PRA.under A.neg en) nz (PRA.under A.neg ok)
  have step := Proof.impElim (Proof.impElim (Service.progressProof a i table pc x log labels w shelf ctx xs cs next) h) en
  exact .impIntro (.impIntro (.impIntro (.conjIntro (.conjLeft step)
    (.conjIntro (casesOf (P := A) (Q := A.neg) (.impIntro (.logical (.premise .zero)))
      (.conjLeft (.conjRight zero)) pos)
      (.conjIntro (.impIntro zero) (.conjRight (.conjRight step)))))))

def progressInPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (progressLaw k init rest fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact progressProof _ _ _ _ _ _ _ _ _ _ _ _ _


end ArithmeticReturn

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
