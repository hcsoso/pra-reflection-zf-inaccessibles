import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularHistory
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
namespace Regular
namespace Refill
open Seal.Regular (question depsCtx stash)
open Reindex

def fits (a y : Term n) :
    Proof Δ (DiagonalRead.accepts (size (Env.obj (Seal.Regular.frame a y))) question) := by
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (Seal.Regular.frame a y)))
  have len : Proof Δ (.eq (size (Env.obj (Seal.Regular.frame a y))) (.numeral 2)) :=
    (mapOne Lists.size reps).eqTrans ((sizeCons _ _).eqTrans
      (mapOne .succ ((sizeCons _ _).eqTrans (mapOne .succ sizeNil))))
  have two := replaceBound len.symmEq (.refl _) (withinSelf (.numeral 2))
  have one := withinPrev two
  have A := ObjectWalk.Scoped.member (incBound one)
  have B := ObjectWalk.Scoped.member (incBound two)
  exact (mapTwo DiagonalRead.widthTest (.refl _) Seal.Regular.questionEq).eqTrans
    (DiagonalRead.compile (A.join B).bind)

def early (edge : Proof Δ (boundedEdge (snapshot k p b) y a)) :
    Proof Δ (Env.live (width k (debit b)) (Env.obj (Seal.Regular.frame a y))) := by
  have reps := Proof.conjLeft (Env.unpack (Proof.refl (Δ := Δ) (Seal.Regular.frame a y)))
  have len := (Prefix.Check.countEq (Δ := Δ) (archive k p) k b).eqTrans (Frame.debitWidth k b).symmEq
  have small := replaceBound len (.refl _) (Proof.conjLeft edge)
  have big := replaceBound len (.refl _) (Proof.conjLeft (Proof.conjRight edge))
  exact Env.liveMap reps (Env.extend big (Env.extend small (Env.emptyLive
    (extendBound small (incBound (fitOfGap (zeroAdd _)))))))

def ticket (table log w xs : Term n)
    (fresh : Proof Δ (ChoiceBatch.fresh k N src.log (debit src.board) .zero dst.log dst.board 0))
    (diag : Proof Δ (Color.Checked.diagonal (snapshot k dst.log dst.board)))
    (env : Proof Δ (Env.live (width k (debit src.board)) (Env.obj w)))
    (funds : Proof Δ (Internal.lower N (required question))) :
    let t := Cutting.memo k N .zero .zero w xs src
    let r := reference log question depsCtx .zero .zero
    let next := Cutting.extended k N .zero question .zero log w xs depsCtx src
    Proof Δ (ByTable.holds N table (snapshot k dst.log dst.board) next question
      (Cutting.value k N .zero .zero w xs src) t r w (Env.obj w)) := by
  let p := src.log
  let b := debit src.board
  have len := Series.next (Δ := Δ) k N p b .zero 0
  have hist := (mapOne Lists.indices len).eqTrans (Travel.Birth.rangeNext _)
  have link := ChoiceBatch.unpack fresh
  have live := Birth.liveAt link (.refl _) hist funds
  have value := TableCopy.construct (p := table) (idxPC := .zero) (l := .zero) w xs
    (.conjIntro ((pageSize (pairFields.left _ _)).eqTrans len)
      (.conjIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (.refl .zero)))) live))
  have objects := freshRows fresh diag env
  exact .conjIntro value (.conjIntro (atEnd _ _ _ _ _ _)
    (.conjIntro (sourceEq _ _ _ _ _) (.conjIntro
      (.conjRight (Support.Check.header _ _ _ _ _ _ _ _ _ _ _))
      (.conjIntro (ObjectWalk.Mixed.onEncoded _ _ _ _ _ _ _ _ objects) (.refl _)))))

def callable (table log d m : Term n)
    (edge : Proof Δ (boundedEdge (snapshot k src.log src.board) y a))
    (gate : Proof Δ (admitted k N log a y d m src))
    (budget : Proof Δ (Internal.lower N (.numeral 2)))
    (pages : Proof Δ (.eq dst.log (Series.logAt k N src.log (debit src.board) .zero 2)))
    (board : Proof Δ (.eq dst.board (Series.body k N src.log (debit src.board) .zero 2))) :
    let w := Seal.Regular.frame a y
    let xs := stash d m
    let next := Cutting.extended k N .zero question .zero log w xs depsCtx src
    Proof Δ (archived k N table dst.log dst.board next (size next) w (Exit.neg question)
      (Cutting.value k N .zero .zero w xs src) (Cutting.cert k N .zero question .zero log w xs depsCtx src)) := by
  let b := debit src.board
  let u := Series.body k N src.log b .zero 1
  let p := Series.logAt k N src.log b .zero 1
  have fresh := ChoiceBatch.register k N src.log b .zero 0 pages board
  have link := ChoiceBatch.unpack fresh
  have diag := afterDiagonal (k := k) (N := N) (p := p) (b := u) (c := .one) (i := .zero) (f := .one)
    (e := .binary (Machine.upperEdges k) u .zero) (archive k dst.log) board
  have data := ticket (src := src) (dst := dst) table log (Seal.Regular.frame a y) (stash d m)
    fresh diag (early edge) (Seal.Regular.paid budget)
  have credit := replaceBound (.refl _) (mapOne .succ Seal.Regular.questionCost.symmEq) budget
  have eq := sourceEq (Δ := Δ) log question depsCtx .zero .zero
  have pay := replaceBound (.refl _) (mapOne .succ (mapOne .succ (mapOne gradeCode eq.symmEq))) credit
  exact Nested.leaf (ByTable.atBirth data (fits _ _)) (.conjIntro (Fresh.referenceBound _ _ _ _ _ _)
    (.conjIntro (Saved.nextTime _ _ _ _ _ 0)
      (.conjIntro (encodedRegistration _ _ _ _ _ _ _ _ link)
        (.conjIntro (Regular.acceptPin _ (.conjLeft gate) (.conjRight (.conjRight gate))) pay))))

end Refill
end Regular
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
