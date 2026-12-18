import TimeTravelZF.BoundaryTableNestedLinkedRecords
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

def callerAt (k : Nat) (scanner : Program 3) (a N table labels log shelf z : Term n) (dst : Row n) :=
  let t := note z
  let r := refAt (fst z)
  let s := snapshot k dst.log dst.board
  Formula.conj (pointsTo log (size log) (source z) t r)
    (.conj (stored k N table dst.log log shelf z)
    (.conj (SourceLog.rule k scanner a (Annotation.origin t) (source z)
      (Annotation.left t) (Annotation.frame t) (savedCtx z))
      (.imp (.eq (Annotation.left t) .zero) (Safe.routes N s labels t r))))

def lookup (old : Proof Δ (Records.holds k scanner a table dst.log log shelf))
    (safe : Proof Δ (Safe.valid k (header (SourceBudget.input k a)).budget dst.log dst.board labels log))
    (hit : Proof Δ (pointsTo log (size log) (source z) (note z) (refAt (fst z)))) :
    Proof Δ (callerAt k scanner a (header (SourceBudget.input k a)).budget table labels log shelf z dst) := by
  have slot := Proof.conjLeft (Proof.conjRight hit)
  refine .conjIntro hit (.conjIntro (Store.lookup (.conjRight old) slot)
    (.conjIntro (SourceLog.read (.conjLeft old) slot) (.impIntro ?_)))
  exact Safe.routeProof assumeEq (Transfer.Dest.classify (PRA.under _ (.conjLeft safe))
    (PRA.under _ (.conjRight safe)) (PRA.under _ hit) assumeEq)

def preserved (pre : Proof Δ (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let src := Batch.Mixed.now k pol g i
    let out := finalLog k pol g i log pc w (bodyArg x) src
    let z := keyAt x ctx cs
    Proof Δ (pointsTo out (size out) (source z) (note z) (refAt (fst z))) := by
  have h := Proof.conjLeft pre
  have h₃ := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have h₅ := Proof.conjRight (Proof.conjRight h₃)
  have h₆ := Proof.conjRight h₅
  have keys := scan (Proof.conjLeft h₆) (Proof.conjLeft h₅)
  have rows := Proof.conjLeft (Proof.conjRight h₆)
  have neg := Shelf.fromContext rows (Proof.conjRight (Proof.conjRight (Proof.conjRight keys)))
  have hold := Proof.conjLeft (Proof.conjLeft (Proof.conjRight neg))
  exact Cert.Vault.Special.Mixed.laterHit _ (Cert.Vault.Special.Mixed.laterHit _
    (.conjLeft (.conjRight hold)))

def resumed (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w y shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let c := bodyArg x
  let out := finalLog k pol g i log pc w c src
  let keys := labelsAfter labels w c
  let pool := padLabels shelf 2
  Formula.conj (exitAt k init rest decide a i x table log pc labels w y ctx cs)
    (.conj (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a (Ordinary.bump 4 i) table out pool keys)
      (callerAt k scanner a (header g).budget table keys out pool (keyAt x ctx cs) dst))

def resume (pre : Proof Δ (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)) :
    Proof Δ (resumed k init rest decide scanner a i x table log pc labels w y shelf ctx cs) := by
  have done := deliver pre
  have ready := records pre done
  have ok := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjLeft ready)))
  exact .conjIntro done (.conjIntro ready (lookup (.conjRight ready) ok (preserved pre)))

def resumeLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w y shelf ctx xs cs : Term n) :=
  Formula.imp (entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)
    (resumed k init rest decide scanner a i x table log pc labels w y shelf ctx cs)

def resumeInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (resumeLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (resume (.logical (.premise .zero)))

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
