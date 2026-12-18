import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastDraw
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
namespace Drawing
open Reindex
open Initial.Journal (bookAt tokens proofsAt)
open Unary (tracking)

def moveTrack (pages : Proof Δ (.eq P p)) (board : Proof Δ (.eq B b))
    (tape : Proof Δ (.eq L labels)) (data : Proof Δ (.eq D log))
    (h : Proof Δ (tracking k N table p b log (size log) labels w ctx xs cs)) :
    Proof Δ (tracking k N table P B D (size D) L w ctx xs cs) := by
  have more := Proof.conjRight h
  have info := Proof.conjRight more
  have both := Proof.conjRight info
  have rows := Fresh.moveRows pages board (Proof.conjLeft both)
  have chk := Tail.change (Paste.viewEq k pages board) (Proof.conjRight both)
  have bnd := mapOne Lists.size data
  have cfg := mapTwo .pairCode (mapTwo .pairCode (Proof.refl N)
    (mapTwo .pairCode (Proof.refl (Nested.world table P B))
      (mapTwo .pairCode (Proof.refl (snapshot k P B)) (mapTwo .pairCode data bnd)))) (Proof.refl w)
  have clock := (mapOne Lists.size tape).eqTrans
    ((Proof.conjLeft info).eqTrans (mapOne Lists.size pages).symmEq)
  refine .conjIntro (Identity.rewriteState pages board (.conjLeft h))
    (.conjIntro (replaceBound (mapOne Lists.size pages).symmEq (.refl _) (.conjLeft more))
      (.conjIntro clock (.conjIntro ?_ (.conjIntro (.conjLeft chk) ?_))))
  · exact .conjIntro (.conjLeft rows) (.conjIntro (.conjLeft (.conjRight rows))
      ((mapTwo _ (.refl _) (mapTwo .pairCode cfg (.refl _))).eqTrans (.conjRight (.conjRight rows))))
  · have old := Proof.conjRight chk
    exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
      ((mapTwo _ (.refl _) (mapTwo .pairCode (mapTwo .pairCode tape (.refl _)) (.refl _))).eqTrans
        (.conjRight (.conjRight old))))

def logStep (t : Term n)
    (h : Proof Δ (tracking k N table p b log (size log) labels w ctx xs cs)) :
    Proof Δ (tracking k N table p b (Travel.snoc log t) (size (Travel.snoc log t)) labels w ctx xs cs) := by
  have more := Proof.conjRight h
  have info := Proof.conjRight more
  have both := Proof.conjRight info
  have le := replaceBound (Travel.Birth.length (Δ := Δ) log t).symmEq (.refl _)
    (withinNext (withinSelf _))
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft more) (.conjIntro (.conjLeft info)
    (.conjIntro (Shelf.increase le (Shelf.extendLog t (.conjLeft both))) (.conjRight both))))

def along (k : Nat) (A : Aux.F) (N table p b labels w t i ctx xs cs : Term n) :=
  let data := bookAt (Initial.Journal.run k A i t N p b w)
  tracking k N table (Series.Dynamic.pagesAt k N p b i) (Initial.pivotAt k N p b i)
    data (size data) (Labels.blanks labels (.unary .succ i)) w ctx xs cs

def carryLaw (k : Nat) (A : Aux.F) (N table p b labels w t i ctx xs cs : Term n) :=
  Formula.imp (tracking k N table p b (bookAt t) (size (bookAt t)) labels w ctx xs cs)
    (along k A N table p b labels w t i ctx xs cs)

def initialTrack (k : Nat) (A : Aux.F) (N table p b labels w t ctx xs cs : Term n) :
    Proof Δ (carryLaw k A N table p b labels w t .zero ctx xs cs) := by
  let Φ := tracking k N table p b (bookAt t) (size (bookAt t)) labels w ctx xs cs
  have tag := (Labels.addBlank (Δ := Φ :: Δ) labels .zero).eqTrans
    (mapTwo Arithmetic.Program.Batch.extend (.refl _) (Labels.noBlanks _))
  have e := Initial.Journal.zero (Δ := Φ :: Δ) k A t N p b w
  have h : Proof (Φ :: Δ) Φ := .logical (.premise .zero)
  exact .impIntro (moveTrack (Series.Dynamic.initialPages k N p b)
    (Series.Dynamic.initialBoard k N p b) tag (mapOne .leftCode (mapOne .leftCode e))
    (Unary.append .zero .zero .one (.binary (Machine.upperEdges k) b .zero) h))

def nextTrack (A : Aux.F) (ih : Proof Δ (carryLaw k A N table p b labels w t i ctx xs cs)) :
    Proof Δ (carryLaw k A N table p b labels w t (.unary .succ i) ctx xs cs) := by
  let Φ := tracking k N table p b (bookAt t) (size (bookAt t)) labels w ctx xs cs
  have old := Proof.impElim (PRA.under Φ ih) (.logical (.premise .zero))
  have now := Unary.append .one .zero .one
    (.binary (Machine.upperEdges k) (Initial.pivotAt k N p b i) .zero) old
  have e := Initial.Journal.step (Δ := Φ :: Δ) k A i t N p b w
  have eq := Annotation.head (Annotation.head e)
  exact .impIntro (moveTrack (Series.Dynamic.nextPages k N p b i)
    (Series.Dynamic.nextBoard k N p b i) (Labels.addBlank _ _) eq (logStep _ now))

end Drawing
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
