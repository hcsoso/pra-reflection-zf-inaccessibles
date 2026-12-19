import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRun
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

namespace Cross
variable {mid dst₀ src₀ : Row n}
open History.Insertion (middleEq lastEq)
open Pages (dotAt)

/-- The domain x and the anchor used to create the two roofs need not
coincide. The domain is below the first roof, and the two roofs are a
marked pair at maximum level. -/
def roofs (k : Nat) (N b x r q h : Term n) :=
  Formula.conj (inBoard k b x)
    (.conj (dotAt k b N (.numeral k) r h .one)
      (.conj (dotAt k b N (.numeral k) q (.unary .succ h) .one)
        (.conj (mem (companions b) (pair r q)) (mem (down b) (pair x r)))))

def moveBoard (eq : Proof Δ (.eq B b)) (old : Proof Δ (roofs k N b x r q h)) :
    Proof Δ (roofs k N B x r q h) := by
  have dots₀ := Proof.conjRight old
  have dots₁ := Proof.conjRight dots₀
  have rows := Proof.conjRight dots₁
  have marks := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode eq))
  have lower := mapOne .rightCode (mapOne .leftCode (mapOne .rightCode eq))
  exact .conjIntro (replaceBound (mapOne (Machine.width k) eq).symmEq (.refl _) (.conjLeft old))
    (.conjIntro (Pages.onBoard eq (.conjLeft dots₀)) (.conjIntro (Pages.onBoard eq (.conjLeft dots₁))
      (.conjIntro (changeMem marks (.conjLeft rows)) (changeMem lower (.conjRight rows)))))

def atTop (levelEq : Proof Δ (.eq a (.numeral k))) (hit : Proof Δ (dotAt k b N a r h .one)) :
    Proof Δ (dotAt k b N (.numeral k) r h .one) :=
  hit.eqTrans (mapOne .succ (mapTwo .pairCode levelEq (.refl _)))

def birth (step : Proof Δ (matchesRow mid (History.Insertion.issue k cfg src₀ o)))
    (domain : Proof Δ (inBoard k (debit src₀.board) x))
    (limit : Proof Δ (Internal.lower (.numeral k) (level k (debit src₀.board) x)))
    (top : Proof Δ (.eq (level k (debit src₀.board) o) (.numeral k))) :
    let v := width k (debit src₀.board)
    Proof Δ (roofs k cfg.budget mid.board x (.unary .succ v) (Ordinary.bump 2 v)
      (.unary .succ (size src₀.log))) := by
  let b := debit src₀.board
  let p := src₀.log
  let N := cfg.budget
  let a := level k b o
  let v := width k b
  have data := Pages.allThree (Δ := Δ) k N p b o
  have marks := Proof.conjRight (History.Insertion.both (Δ := Δ) (k := k) (b := b) (x := o) N p (.refl _))
  have edge := Pages.Collect.aboveDomain N p domain (replaceBound top.symmEq (.refl _) limit)
  have m := middleEq (Δ := Δ) k N p b o
  have l := (lastEq (Δ := Δ) k N p b o a).eqTrans (mapOne .succ m)
  have len := (History.Insertion.lengthEq (Δ := Δ) k N p b o a).eqTrans (mapOne .succ l)
  exact moveBoard (.conjLeft (.conjRight step))
    (.conjIntro (replaceBound len.symmEq (.refl _) (withinNext (withinNext (withinNext domain))))
      (.conjIntro (atTop top (.conjLeft (.conjRight data))) (.conjIntro (atTop top (.conjRight (.conjRight data)))
        (.conjIntro ((mapTwo Lists.member (.refl _) (mapTwo .pairCode m.symmEq l.symmEq)).eqTrans marks) edge))))

def pay (old : Proof Δ (roofs k N b x r q h)) :
    Proof Δ (roofs k N (debit b) x r q h) := by
  have dots₀ := Proof.conjRight old
  have dots₁ := Proof.conjRight dots₀
  have rows := Proof.conjRight dots₁
  have marks : Proof Δ (.eq (companions (debit b)) (companions b)) :=
    (mapOne .leftCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.left _ _)
  have parts₀ : Proof Δ (.eq (parts (debit b)) (parts b)) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  exact .conjIntro (Batch.chargedLive (.conjLeft old))
    (.conjIntro (Frame.debitSlot (.conjLeft dots₀)) (.conjIntro (Frame.debitSlot (.conjLeft dots₁))
      (.conjIntro (changeMem marks (.conjLeft rows)) (changeMem (mapOne .rightCode parts₀) (.conjRight rows)))))

def draw (p c i f e : Term n) (old : Proof Δ (roofs k N b x r q h)) :
    Proof Δ (roofs k N (afterBirth k N p b c (tag i f e)) x r q h) := by
  have dots₀ := Proof.conjRight old
  have dots₁ := Proof.conjRight dots₀
  have rows := Proof.conjRight dots₁
  have edge := Permanent.preserve N p c i f e (.conjLeft old)
    (Paste.boundOf (.conjLeft dots₀)) (.conjRight rows)
  exact .conjIntro (replaceBound (widthAfter _ _ _ _ _ _ _ _).symmEq (.refl _) (withinNext (.conjLeft old)))
    (.conjIntro (Frame.birthSlot _ _ _ _ _ _ (.conjLeft dots₀))
      (.conjIntro (Frame.birthSlot _ _ _ _ _ _ (.conjLeft dots₁))
        (.conjIntro (changeMem (marksAfter _ _ _ _ _ _ _ _) (catLeft _ (.conjLeft rows))) edge)))

def series (p : Term n) (len : Nat) (old : Proof Δ (roofs k N b x r q h)) :
    Proof Δ (roofs k N (Series.body k N p (debit b) .zero len) x r q h) := by
  induction len with
  | zero => exact pay old
  | succ j ih => exact draw _ _ _ _ _ ih

def retained (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (old : Proof Δ (roofs k (header g).budget (Batch.Mixed.now k policy g i).board x r q h)) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (roofs k (header g).budget (Pages.Collect.firstPage k (header g).budget dst) x r q h) := by
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  exact series _ 1 (moveBoard eq (series _ 2 old))

def remaining (step : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (room : Proof Δ (Internal.lower (Frame.fuel
      (Pages.Collect.firstPage k (header g).budget (Batch.Mixed.now k policy g i))) (.numeral 2))) :
    let dst := Batch.Mixed.now k policy g (.unary .succ i)
    Proof Δ (Internal.lower (Frame.fuel (Pages.Collect.firstPage k (header g).budget dst)) .one) := by
  let dst := Batch.Mixed.now k policy g (.unary .succ i)
  let N := (header g).budget
  let src := Batch.Mixed.now k policy g i
  let p := Series.logAt k N src.log (debit src.board) .zero 1
  let b := Pages.Collect.firstPage k N src
  have eq := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq))).eqTrans
    (controlEq (afterEq k N p b .one .zero .one (.binary (Machine.upperEdges k) b .zero)))
  have capacity := replaceBound (mapOne .leftCode ctl).symmEq (.refl _) room
  have final := Frame.pastControls (Δ := Δ) k N dst.log dst.board .zero .one
    (.binary (Machine.upperEdges k) (debit dst.board) .zero)
  exact replaceBound (leftField final).symmEq (.refl _) (prevAllowance capacity)

end Cross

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
