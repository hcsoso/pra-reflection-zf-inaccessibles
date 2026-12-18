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

open Support.Check.Origin (colHole collectionGrades)
open Support.Check.Scope (twoArgs collectForm)

def serviceFrame (k : Nat) (src : Row n) (w x : Term n) :=
  triggerFrame 5 w (Ordinary.bump 2 (width k src.board))
    (pair (firstArg x) (matrixAt x)) (Ordinary.bump 2 (size src.log))

def serviceLog (k : Nat) (N log pc w x : Term n) (src dst : Row n) :=
  nextLog k N log (colHole (firstArg x) (matrixAt x)) dst.log
    (debit dst.board) pc (serviceFrame k src w x)

def scopeAt (env : Proof Δ (Env.live v (Env.obj w))) (info : Proof Δ (facts w ctx x)) :
    Proof Δ (twoArgs (Ordinary.bump 2 v) (Env.obj w) (pair (firstArg x) (matrixAt x))) := by
  have idx := Proof.conjLeft info
  have sc := Proof.conjLeft (Proof.conjRight info)
  exact .conjIntro (replaceBound (predSucc (.unary .succ v)).symmEq (.refl _) (withinNext env))
    (.conjIntro (replaceBound (.refl _) (mapOne .succ (pairFields.left _ _).symmEq) idx)
      (liveEq (mapTwo scopedZF (.refl _) (pairFields.right _ _).symmEq) sc))

def extendTape (old : Proof Δ (Safe.valid k N p b labels log)) :
    Proof Δ (Safe.valid k N p b (padLabels labels 7) log) :=
  .conjIntro (.conjLeft old) (SetLog.advance (fun h => h) (fun hit => padKeep 7 hit) (.conjRight old))

def registered (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i pc x log labels w : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let last := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  Safe.valid k (header g).budget last.log last.board (padLabels labels 7)
    (serviceLog k (header g).budget log pc w x src dst)

def register {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (registered k init rest decide a i pc x log labels w) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let N := (header g).budget
  let src := Batch.Mixed.now k pol g i
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let v := Ordinary.bump 2 (width k src.board)
  let h := Ordinary.bump 2 (size src.log)
  let j := firstArg x
  let c := matrixAt x
  let kind := tagTerm 5 (pair j c)
  have ready := Proof.conjLeft pre
  have cur := Proof.conjLeft (Proof.conjLeft ready)
  have safe := Proof.conjRight (Proof.conjRight (Proof.conjRight cur))
  have site := Proof.conjLeft (Proof.conjRight ready)
  have env := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight site)))
  have args := Proof.impElim (Proof.impElim (startProof a i table pc x log labels w shelf ctx xs cs next) pre) en
  have facts₀ := Proof.conjLeft args
  have paid := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight args)))
  have costs := collectionGrades paid
  have credit := Support.Check.Origin.Weight.credit TriggerKeys.swapFirst
    (Proof.conjLeft (Proof.conjRight facts₀)) (Proof.conjRight costs)
  have origin := Support.Check.Origin.admit w v 5 (Support.Check.Origin.collectionFact
    (padLabels labels 7) (Env.obj w) h (Proof.conjLeft costs) credit)
  have shape := Support.Check.Scope.build w h 5 (collectForm (scopeAt env facts₀))
  have path := Proof.impElim (Proof.impElim (runProof a i table pc x log labels w shelf ctx xs cs next) pre) en
  have last := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight path)))
  have read := Proof.conjRight (Proof.conjLeft last)
  have ev := (mapOne .succ (mapOne .succ (Frame.debitWidth (Δ := Δ) k src.board))).eqTrans
    (Support.Check.savedRep w v kind h).symmEq
  have demand := Support.Check.refit ev (savedKey w v kind h).symmEq
    (Support.Check.savedChoice w v h j c).symmEq read
  have cond := Support.Check.collect demand (Support.Check.savedTag w v h (pair j c) 5)
  have step := Proof.conjLeft (Proof.conjRight last)
  have trace := Proof.conjLeft (Proof.conjRight (Proof.conjRight last))
  have first := Safe.pairStep (Proof.conjLeft trace) (Safe.triple step (extendTape safe))
  have log₁ := Safe.register (src₀ := dst) pc (colHole j c) first cond origin shape
    (savedLive _ _ _ (nodeLive _ _))
  have log₂ := Safe.pairStep (Proof.conjLeft (Proof.conjRight trace)) log₁
  have back := Proof.conjRight (Proof.conjRight trace)
  exact Safe.relocate _ (.conjLeft (.conjRight (.conjRight back))) log₂

def serviceLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
      (registered k init rest decide a i pc x log labels w))

def serviceProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (serviceLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (register h (.logical (.premise .zero))))

def serviceInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (serviceLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact serviceProof _ _ _ _ _ _ _ _ _ _ _ _ _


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
