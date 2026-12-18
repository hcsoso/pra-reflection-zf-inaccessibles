import TimeTravelZF.BoundaryTableNestedLinkedBookCollectMotion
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

namespace Unary

def widthPair (k : Nat) (N p b : Term n) :
    Proof Δ (.eq (width k (Series.body k N p (debit b) .zero 2))
      (.unary .succ (.unary .succ (width k b)))) := by
  let u := Series.body k N p (debit b) .zero 1
  exact (widthAfter k N (savedPage p (debit b)) u (Series.flag 1) .zero .one
    (.binary (Machine.upperEdges k) u .zero)).eqTrans
    (mapOne .succ ((widthAfter k N p (debit b) (Series.flag 0) .zero .one
      (.binary (Machine.upperEdges k) (debit b) .zero)).eqTrans (mapOne .succ (Frame.debitWidth _ _))))

def descendWith {W : Term n} {tag : Nat} {G : Term n}
    (old : Proof Δ (localSite k scanner a table pc x w ctx (Batch.Mixed.now k policy g i)))
    (shape : Proof Δ (.eq x (unaryCell tag (TreeScan.argument x) ctx (lhs x))))
    (move : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (extend : Proof Δ (Env.live (width k (Batch.Mixed.now k policy g (.unary .succ i)).board) (Env.obj w)) →
      Proof Δ (Env.live (width k (Batch.Mixed.now k policy g (.unary .succ i)).board) (Env.obj W)))
    (fit : Proof Δ (WidthScan.valid (lhs x) (size (Env.obj W))))
    (proof : Proof Δ (TreeScan.provesAt scanner (lhs x) G)) :
    Proof Δ (localSite k scanner a table pc (lhs x) W G (Batch.Mixed.now k policy g (.unary .succ i))) := by
  let src := Batch.Mixed.now k policy g i
  have site := Placement.place (Placement.expand (Proof.conjLeft old) (mapOne tableCode shape))
  have amounts := Proof.conjRight old
  have entry := transferCost shape (Proof.conjLeft amounts)
  have cost := replaceBound (.refl _) (SourceBudget.demandEq shape) (Proof.conjLeft (Proof.conjRight amounts))
  have smaller := SourceBudget.unaryBounds (.refl _) cost
  have frame := Proof.conjRight (Proof.conjRight amounts)
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight move))
  have eq := (mapOne (Machine.width k) (Proof.conjLeft data)).eqTrans
    (widthPair k (header g).budget src.log src.board)
  have grade := Proof.conjLeft (Proof.conjRight data)
  have paid := Proof.conjRight (Proof.conjRight (Proof.conjRight data))
  have childEntry := Ordinary.childOne entry (.conjLeft smaller) (.conjLeft paid) (.conjRight paid)
  have level := Proof.conjLeft (Proof.conjRight (Proof.conjRight frame))
  exact .conjIntro (Placement.unary site) (.conjIntro childEntry (.conjIntro (.conjRight smaller)
    (.conjIntro (extend (replaceBound eq.symmEq (.refl _) (withinNext (withinNext (.conjLeft frame)))))
    (.conjIntro fit (.conjIntro (replaceBound grade.symmEq (.refl _) level) proof)))))

def descend {tag : Nat} {G : Term n}
    (old : Proof Δ (localSite k scanner a table pc x w ctx (Batch.Mixed.now k policy g i)))
    (shape : Proof Δ (.eq x (unaryCell tag (TreeScan.argument x) ctx (lhs x))))
    (move : Proof Δ (Batch.Mixed.pairResult k policy g i))
    (fit : Proof Δ (WidthScan.valid (lhs x) (size (Env.obj w))))
    (proof : Proof Δ (TreeScan.provesAt scanner (lhs x) G)) :
    Proof Δ (localSite k scanner a table pc (lhs x) w G (Batch.Mixed.now k policy g (.unary .succ i))) :=
  descendWith old shape move (fun h => h) fit proof

def child (k : Nat) (init : Program 1) (rest fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs : Term n) :=
  let h := TreeScan.argument x
  let X := Reindex.subset ctx h xs
  let C := Reindex.subset ctx h cs
  live k init (emitAt rest) (Shared.update k (decideAt fallback)) scanner a (.unary .succ i)
    table pc (lhs x) log (padLabels labels 2) w shelf h X C
    (.unary Schedule.selectCode (Decode.branch pc (lhs x) w h X C log shelf))

variable {next : Term n}

def step
    (old : Proof Δ (live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (shape : Proof Δ (.eq x (unaryCell 1 (TreeScan.argument x) ctx (lhs x))))
    (sub : Proof Δ (Travel.sub (TreeScan.argument x) ctx))
    (proof : Proof Δ (TreeScan.provesAt scanner (lhs x) (TreeScan.argument x))) :
    Proof Δ (child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjLeft old))
  have frame := Proof.conjRight (Proof.conjRight (Proof.conjRight site))
  have fit := WidthScan.keepPart (WidthScan.change shape (.refl _) (Proof.conjLeft (Proof.conjRight frame)))
  have out := advance old (Thin.select _ _ _ _ _ _ shape)
  have pulse := Proof.conjLeft out
  have localChild := descend site shape (Proof.conjLeft pulse) fit proof
  have rows := Proof.conjRight out
  have chk := Proof.conjRight rows
  have saved := Proof.conjRight pulse
  exact .conjIntro (.conjIntro (.conjLeft saved) (.conjIntro localChild
    (.conjIntro (Shelf.restrict (.conjLeft rows) sub) (Schedule.selectEq _ _ _ _ _ _ _ _))))
    (.conjIntro (.conjLeft (.conjRight saved)) (.conjIntro
      (.conjIntro (Ledger.Physical.keep (.conjLeft chk) sub) (TreeCheck.keep (.conjRight chk) sub))
      (.conjRight (.conjRight saved))))

def keep (d : Nat)
    (old : Proof Δ (live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (enabled : Proof Δ (TreeScan.enabled (Keep.rule d) scanner x ctx)) :
    Proof Δ (child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  have parts := Keep.elim enabled
  exact step old (.conjLeft parts) (Links.subsetBridge d (.conjLeft (.conjRight parts)))
    (.conjRight (.conjRight parts))

def single
    (old : Proof Δ (live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (enabled : Proof Δ (TreeScan.enabled Single.rule scanner x ctx)) :
    Proof Δ (child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  let h := Single.one (Single.item x)
  have details := Single.elim enabled
  have cell := Proof.conjLeft details
  have eq : Proof Δ (.eq (TreeScan.argument x) h) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  have sub := subCons (Links.memberBridge (Proof.conjLeft (Proof.conjRight details))) (subNil ctx)
  exact step old (cell.eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) eq.symmEq)
      (.refl _))) (.refl _))) ((mapTwo Lists.included eq (.refl _)).eqTrans sub)
    ((mapTwo (TreeScan.checkAt scanner) (.refl _) eq).eqTrans (.conjRight (.conjRight details)))

def fresh
    (old : Proof Δ (live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner
      a i table pc x log labels w shelf ctx xs cs next))
    (enabled : Proof Δ (TreeScan.enabled TreeScan.Fresh.keepRule scanner x ctx)) :
    Proof Δ (child k init rest decide scanner a i table pc x log labels w shelf ctx xs cs) := by
  let h := TreeScan.argument x
  have details := TreeScan.Fresh.keepElim enabled
  have eq := Proof.conjLeft (Proof.conjRight details)
  have cellEq : Proof Δ (.eq x (unaryCell 1 h ctx (lhs x))) :=
    (Proof.conjLeft details).eqTrans (mapTwo .nodeCode
      (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (.refl (tagTerm 1 h)) eq.symmEq))
      (.refl (pair (lhs x) .zero)))
  have diag : Proof Δ (Travel.sub h h) :=
    .conjLeft (diagonalLaw.prove diagonalRules h .zero .zero)
  have inclusion := (mapTwo Lists.included (.refl h) eq).eqTrans
    (Travel.weaken TreeScan.Fresh.bank (Travel.weaken TreeScan.Fresh.banks diag))
  exact step old cellEq inclusion (.conjRight (.conjRight details))

def law (k : Nat) (init : Program 1) (rest decide scanner test : Program 3) : Formula 0 :=
  (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.imp
    (live k init (emitAt rest) (Shared.update k (decideAt decide)) scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
    (.imp (TreeScan.enabled test scanner (.var 8) (.var 3))
      (child k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1)))))))))))))))))

def keepInPRA (k : Nat) (d : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (law k init rest decide scanner (Keep.rule d)) := by
  unfold law
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (keep d (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def singleInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (law k init rest decide scanner Single.rule) := by
  unfold law
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (single (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def freshInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof [] (law k init rest decide scanner TreeScan.Fresh.keepRule) := by
  unfold law
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (fresh (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

end Unary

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
