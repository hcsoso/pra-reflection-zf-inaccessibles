import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyCollect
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}
open Call (activeCall requestAt responseAt regularResult)
open Ledger.Minimum.Gate (catalog)

def alternatives (k : Nat) (N table p b log labels w z x c m : Term n) :=
  let F := bodyOf (Annotation.frame (note z))
  let case3 := Formula.conj (.eq m (.numeral 3))
    (.conj (Safe.insertion false N (snapshot k p b) labels (note z) (refAt (fst z)))
      (leftAnswer k N table p b log labels w F x c))
  let case4 := Formula.conj (.eq m (.numeral 4))
    (.conj (Safe.insertion true N (snapshot k p b) labels (note z) (refAt (fst z)))
      (rightAnswer k N table p b log labels w F x c))
  let case5 := Formula.conj (.eq m (.numeral 5))
    (.conj (Safe.collection N (snapshot k p b) (note z) (refAt (fst z)))
      (collectionAnswer k N table p b log labels w (fst F) (snd F) x c))
  Formula.imp case3.neg (.imp case4.neg case5)

def analyze (ok : Proof Δ (certified k N table p b log labels w (source z) x c))
    (eq : Proof Δ (.eq m (Service.mode (note z))))
    (options : Proof Δ (Safe.options N (snapshot k p b) labels (note z) (refAt (fst z)))) :
    Proof Δ (alternatives k N table p b log labels w z x c m) := by
  let F := bodyOf (Annotation.frame (note z))
  let P3 := Safe.insertion false N (snapshot k p b) labels (note z) (refAt (fst z))
  let C3 := Formula.conj (.eq m (.numeral 3)) (.conj P3
    (leftAnswer k N table p b log labels w F x c))
  let P4 := Safe.insertion true N (snapshot k p b) labels (note z) (refAt (fst z))
  let C4 := Formula.conj (.eq m (.numeral 4)) (.conj P4
    (rightAnswer k N table p b log labels w F x c))
  let P5 := Safe.collection N (snapshot k p b) (note z) (refAt (fst z))
  let C5 := Formula.conj (.eq m (.numeral 5)) (.conj P5
    (collectionAnswer k N table p b log labels w (fst F) (snd F) x c))
  have get3 : Proof Δ (.imp P3 C3) := by
    have row : Proof (P3 :: Δ) P3 := .logical (.premise .zero)
    have tag := (PRA.under P3 eq).eqTrans (Service.large (j := 2) (Proof.conjLeft row))
    have data := Proof.conjRight (Proof.conjRight row)
    have same := Proof.conjLeft (Proof.conjLeft (Proof.conjRight data))
    exact .impIntro (.conjIntro tag (.conjIntro row (left (relabel same (PRA.under P3 ok)))))
  have get4 : Proof Δ (.imp P4 C4) := by
    have row : Proof (P4 :: Δ) P4 := .logical (.premise .zero)
    have tag := (PRA.under P4 eq).eqTrans (Service.large (j := 3) (Proof.conjLeft row))
    have data := Proof.conjRight (Proof.conjRight row)
    have same := Proof.conjLeft (Proof.conjLeft (Proof.conjRight data))
    exact .impIntro (.conjIntro tag (.conjIntro row (right (relabel same (PRA.under P4 ok)))))
  have get5 : Proof Δ (.imp P5 C5) := by
    have row : Proof (P5 :: Δ) P5 := .logical (.premise .zero)
    have tag := (PRA.under P5 eq).eqTrans (Service.large (j := 4) (Proof.conjLeft row))
    have data := Proof.conjRight (Proof.conjRight row)
    have same := Proof.conjLeft (Proof.conjRight data)
    exact .impIntro (.conjIntro tag (.conjIntro row (collect (relabel same (PRA.under P5 ok)))))
  have no3 : Proof (C3.neg :: Δ) P3.neg := .impIntro
    (.impElim (.logical (.premise (.succ .zero)))
      (.impElim (PRA.under _ (PRA.under _ get3)) (.logical (.premise .zero))))
  have no4 : Proof (C4.neg :: C3.neg :: Δ) P4.neg := .impIntro
    (.impElim (.logical (.premise (.succ .zero)))
      (.impElim (PRA.under _ (PRA.under _ (PRA.under _ get4))) (.logical (.premise .zero))))
  have remaining := Proof.impElim (PRA.under C3.neg options) no3
  exact .impIntro (.impIntro (.impElim (PRA.under _ (PRA.under _ get5))
    (.impElim (PRA.under _ remaining) no4)))

end SetReply
end Replay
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
