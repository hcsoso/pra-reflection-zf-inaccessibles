import TimeTravelZF.BoundaryTableNestedLinkedBookCollectArithmeticClear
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

def insertChecks (k : Nat) (init : Program 1) (rest decide _scanner : Program 3)
    (a i x _table log pc _labels w shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let code := Block.exitCode k init rest decide g i
  let out := finalLog k pol g i log pc w (bodyArg x) src
  let z := keyAt x ctx cs
  let q := Term.binary (ReturnCode.direct k) g code
  let pool := padLabels shelf 2
  checks out pool
    (TreeScan.push (source z) (savedCtx z))
    (TreeScan.push (fst (snd (snd q))) (savedXs z))
    (TreeScan.push (returnTree k z w (targetAt x) q) (savedTrees pool z))

def insertLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest (Shared.update k decide) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Book.nextState k init rest (Shared.update k decide) scanner a i x table log pc labels w shelf ctx cs)
        (insertChecks k init rest (Shared.update k decide) scanner a i x table log pc labels w shelf ctx cs))))

def insertProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (insertLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest (Shared.update k decide) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx
  let R := checks log shelf ctx xs cs
  have pre : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have en : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have old : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  have done := Shared.insert pre en
  refine .impIntro (.impIntro (.impIntro (.conjIntro done ?_)))
  have tree := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft done)))
  have ready := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))
  have site := Proof.conjLeft (Proof.conjRight ready)
  have width := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight site))))
  have keys := Source.scan en width
  have deny := Proof.conjRight (Proof.conjRight (Proof.conjRight keys))
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext rows deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  exact joinSaved (z := keyAt x ctx cs) tree (insertClear x) same
    (appendEmpty k _ _ _ _ _ _ (appendEmpty k _ _ _ _ _ _ (.conjLeft old)))
    (Cert.Vault.Special.Mixed.laterHit _ (Cert.Vault.Special.Mixed.laterHit _ hit))

def insertInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (insertLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact insertProof _ _ _ _ _ _ _ _ _ _ _ _ _


def collectChecks (k : Nat) (init : Program 1) (rest decide _scanner : Program 3)
    (a i x _table log pc _labels w shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let code := Block.exitCode k init rest decide g i
  let out := logAt k init rest decide a i pc x log w
  let z := ticket x ctx cs
  let q := Term.binary (Collection.direct k) g code
  let pool := Travel.snoc shelf .zero
  checks out pool
    (TreeScan.push (source z) (savedCtx z))
    (TreeScan.push (fst (snd (snd q))) (savedXs z))
    (TreeScan.push (returnTree k z w (target x) q) (savedTrees pool z))

def collectLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest (Shared.update k decide) scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx) (.imp (checks log shelf ctx xs cs)
      (.conj (Shared.nextCollection k init rest (Shared.update k decide) scanner a i x table log pc labels w shelf ctx cs)
        (collectChecks k init rest (Shared.update k decide) scanner a i x table log pc labels w shelf ctx cs))))

def collectProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (collectLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest (Shared.update k decide) scanner a i table pc x log labels w shelf ctx xs cs next
  let Q := TreeScan.enabled Replace.rule scanner x ctx
  let R := checks log shelf ctx xs cs
  have pre : Proof (R :: Q :: P :: Δ) P := .logical (.premise (.succ (.succ .zero)))
  have en : Proof (R :: Q :: P :: Δ) Q := .logical (.premise (.succ .zero))
  have old : Proof (R :: Q :: P :: Δ) R := .logical (.premise .zero)
  have done := Shared.collect pre en
  refine .impIntro (.impIntro (.impIntro (.conjIntro done ?_)))
  have tree := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft done)))
  have ready := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))
  have keys := Proof.impElim (Proof.impElim (Collection.checked a i table pc x log labels w shelf ctx xs cs next) pre) en
  have deny := Proof.conjRight (Proof.conjRight (Proof.conjLeft keys))
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext rows deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have hit := Proof.conjLeft (Proof.conjRight (Proof.conjLeft call))
  exact joinSaved (z := ticket x ctx cs) tree (collectClear x) same
    (appendEmpty k _ _ _ _ _ _ (.conjLeft old))
    (Cert.Vault.Special.Mixed.laterHit _ hit)

def collectInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (collectLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact collectProof _ _ _ _ _ _ _ _ _ _ _ _ _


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
