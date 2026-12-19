import TimeTravelZF.BoundaryTableNestedLinkedBookCollectHistory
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

open Support.Check.Origin (colHole collectionKey)

def diagonal (v h : Term n) (rows : Proof Δ (Shelf.valid k N table p b log bound w ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg (target x)))) :
    Proof Δ (DiagonalRead.accepts (size (Env.obj (triggerFrame 5 w v (pair (firstArg x) (matrixAt x)) h)))
      (colHole (firstArg x) (matrixAt x))) := by
  let d := pair (firstArg x) (matrixAt x)
  have opened := Relabel.recodeBoth (collectionKey (firstArg x) (matrixAt x)).symmEq (Prepare.denyScope rows deny)
  have body := Pass.underNeg (Pass.underObject opened Joint.probeOne)
  have obj := Proof.conjLeft (Env.saveEq (Δ := Δ) w v (pair (tagTerm 5 d) h))
  have e := (mapTwo (Lists.transform (.proj 1)) obj (Proof.refl (.one : Term n))).eqTrans
    (Joint.maskPush _ _)
  exact DiagonalRead.certify (Pass.bindings e e body)

def treeResult (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i table pc x log w ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let mid := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let N := (header g).budget
  let z := ticket x ctx cs
  let u := Merge.image k (Shelf.saved z) (Ordinary.bump 2 (width k src.board))
  Formula.conj (Travel.Agreement.agrees (snapshot k dst.log dst.board) u u)
    (treeAt k N dst (Shelf.saved z) (trip N z) table (logAt k init rest decide a i pc x log w)
      log (colHole (firstArg x) (matrixAt x)) pc (serviceFrame k src w x) mid)

def activate {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (treeResult k init rest decide a i table pc x log w ctx cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let N := (header g).budget
  let src := Batch.Mixed.now k pol g i
  let mid := Batch.Mixed.now k pol g (Ordinary.bump 2 i)
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let u := debit src.board
  let o := CollectRequest.anchorAt g (pt w (firstArg x))
  let z := ticket x ctx cs
  let v := width k src.board
  let f := colHole (firstArg x) (matrixAt x)
  have path := run pre en
  have step := Proof.conjLeft path
  have trace := Proof.conjLeft (Proof.conjRight path)
  have left := Proof.conjLeft trace
  have right := Proof.conjLeft (Proof.conjRight trace)
  have ret := Proof.conjRight (Proof.conjRight trace)
  have ready := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))
  have site := Proof.conjLeft (Proof.conjRight ready)
  have env := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight site)))
  have args := Proof.impElim (Proof.impElim (startProof a i table pc x log labels w shelf ctx xs cs next) pre) en
  have deny := Proof.conjRight (Proof.conjRight (Proof.conjLeft args))
  have full := Proof.conjRight (Proof.conjRight args)
  have paid := Proof.conjLeft (Proof.conjRight full)
  have cap := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight full))))
  have top := replaceBound (.refl _) (mapOne gradeCode
    (collectionKey (Δ := Δ) (firstArg x) (matrixAt x))) (withinSelf _)
  have hole := Support.Check.Origin.openNeg (Support.Check.Origin.unbind top)
  have cost := extendBound paid (incBound hole)
  have widthEq := (secondKey left).eqTrans (mapOne .succ (mapOne .succ (firstKey step)))
  have early : Proof Δ (Env.live (atKey k N mid) (Env.obj (serviceFrame k src w x))) := by
    refine Env.saveLive _ (replaceBound widthEq.symmEq (.refl _) ?_)
      (replaceBound widthEq.symmEq (.refl _) ?_)
    · exact withinNext (withinNext (withinNext (withinNext (withinNext env))))
    · exact withinNext (withinNext (withinSelf (Ordinary.bump 3 v)))
  have two := launchPair (f := f) table log pc right early (withinPrev cost)
  have data := Proof.conjRight (Proof.conjRight ret)
  have transfer := TableCopy.shift (dst₀ := dst) (v := Shelf.saved z) two
    (.conjLeft data) (.conjLeft (.conjRight data)) (withinPrev cap)
  have ctl := (History.Insertion.control (Δ := Δ) k N src.log u o (level k u o)).eqTrans
    (Merge.controlEq (.refl u))
  have ptr := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (Proof.conjLeft (Proof.conjRight step)))))).eqTrans (rightField ctl)
  have tail := Proof.conjRight (Proof.conjRight (Proof.conjRight left))
  have spend := Proof.conjRight (Proof.conjRight (Proof.conjRight tail))
  have start := (Proof.conjRight spend).eqTrans (ptr.eqTrans (Proof.conjLeft (Proof.conjLeft (Proof.conjRight site))))
  refine .conjIntro (Active.self 5 (.conjLeft transfer)) ?_
  exact Active.recover transfer (diagonal _ _ rows deny) (Saved.nextTime _ _ _ _ _ 0)
    (pin _ _ _ start) (Reserve.floor cost cap)

def treeLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
      (treeResult k init rest decide a i table pc x log w ctx cs))

def treeProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (treeLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (activate h (.logical (.premise .zero))))

def treeInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (treeLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact treeProof _ _ _ _ _ _ _ _ _ _ _ _ _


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
