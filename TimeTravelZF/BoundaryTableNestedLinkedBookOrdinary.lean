import TimeTravelZF.BoundaryTableNestedLinkedBookShapes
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

def ordinaryKey (old : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (safe : Proof Δ (Safe.valid k N p b labels log))
    (deny : Proof Δ (mem ctx (Exit.neg (targetAt x)))) :
    Proof Δ (nonzeroTerm (Annotation.left (note (keyAt x ctx cs)))) := by
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext old deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  apply Proof.impIntro
  have cls := Transfer.Dest.classify (PRA.under _ (Proof.conjLeft safe))
    (PRA.under _ (Proof.conjRight safe)) (PRA.under _ hit) assumeEq
  exact Shapes.exclude (PRA.under _ same) (Safe.routeProof assumeEq cls)

def nonzero {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)) :
    Proof Δ (nonzeroTerm (Annotation.left (note (keyAt x ctx cs)))) := by
  have ready := Proof.conjLeft pre
  have cur := Proof.conjLeft (Proof.conjLeft ready)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have site := Proof.conjLeft (Proof.conjRight ready)
  have width := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight site))))
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))
  have keys := Source.scan en width
  exact ordinaryKey rows safe (.conjRight (.conjRight (.conjRight keys)))

variable {service fallback : Program 3}

def advance {next : Term n}
    (pre : Proof Δ (live k init rest (Prepare.update k service fallback) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)) :
    Proof Δ (nextState k init rest (Prepare.update k service fallback) scanner
      a i x table log pc labels w shelf ctx cs) := by
  have out := Proof.impElim (Proof.impElim (insertProof a i table pc x log labels w shelf ctx xs cs next) pre) en
  exact .impElim (.conjRight (.conjRight (.conjRight out))) (nonzero pre en)

def passedAt (k : Nat) (init : Program 1) (rest decide : Program 3) (a i : Term n) :=
  Inputs.passes (Batch.Mixed.check k (Block.policyAt k init rest decide)) i (SourceBudget.input k a)

def progressLaw (k : Nat) (init : Program 1) (rest service fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let d := Prepare.update k service fallback
  Formula.imp (live k init rest d scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)
    (.conj (nonzeroTerm (Annotation.left (note (keyAt x ctx cs))))
    (.conj (passedAt k init rest d a (Ordinary.bump 1 i))
    (.conj (passedAt k init rest d a (Ordinary.bump 2 i))
    (.conj (passedAt k init rest d a (Ordinary.bump 3 i))
    (.conj (passedAt k init rest d a (Ordinary.bump 4 i))
      (nextState k init rest d scanner a i x table log pc labels w shelf ctx cs)))))))

def progressProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (progressLaw k init rest service fallback scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let d := Prepare.update k service fallback
  let P := live k init rest d scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  have en : Proof (E :: P :: Δ) E := .logical (.premise .zero)
  have out := advance h en
  have four := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft (Proof.conjLeft out)))
  have three := Inputs.previous four
  have two := Inputs.previous three
  exact .impIntro (.impIntro (.conjIntro (nonzero h en) (.conjIntro (Inputs.previous two)
    (.conjIntro two (.conjIntro three (.conjIntro four out))))))

def progressInPRA (k : Nat) (init : Program 1) (rest service fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (progressLaw k init rest service fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact progressProof _ _ _ _ _ _ _ _ _ _ _ _ _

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
