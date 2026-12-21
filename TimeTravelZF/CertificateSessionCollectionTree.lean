import TimeTravelZF.CertificateSessionInsertDelivery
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
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220


namespace CollectionDelivery
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairStep renaming result → pairData
set_option maxHeartbeats 3000000

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.LinkCall renaming resultAt → callResult
variable {v₁ v₂ v₃ v₄ : Term n}
set_option maxHeartbeats 8000000

open Support.Check.Origin (colHole collectionKey)
open Collection (ticket matrixAt serviceFrame serviceLog diagonal answerCode)
def treeResult (k : Nat) (g v₀ v₂ v₄ table pc x log w ctx cs : Term n) :=
  let src := Generate.decode v₀
  let mid := Generate.decode v₂
  let dst := Generate.decode v₄
  let N := (header g).budget
  let z := Collection.ticket x ctx cs
  let u := Merge.image k (Shelf.saved z) (Ordinary.bump 2 (width k src.board))
  Formula.conj (Travel.Agreement.agrees (snapshot k dst.log dst.board) u u)
    (treeAt k N dst (Shelf.saved z) (trip N z) table (serviceLog k N log pc w x src mid)
      log (colHole (firstArg x) (matrixAt x)) pc (serviceFrame k src w x) mid)

def activate (pc : Term n)
    (step : Proof Δ (matchesRow (Generate.decode v₁)
      (History.Insertion.issue k (header g) (Generate.decode v₀) (CollectRequest.anchorAt g (pt w (firstArg x))))))
    (left : Proof Δ (pairData k g v₁ v₂))
    (right : Proof Δ (pairData k g v₂ v₃))
    (ret : Proof Δ (SetArrival.landed k g v₃ v₄ (Collection.ticket x ctx cs)))
    (env : Proof Δ (Env.live (width k (Generate.decode v₀).board) (Env.obj w)))
    (fuel : Proof Δ (Ordinary.entry (Generate.decode v₀).board (Travel.Funding.depth x)))
    (info : Proof Δ (Collection.facts w ctx x))
    (full : Proof Δ (Collection.funded k (header g).budget (Generate.decode v₀).log (Generate.decode v₀).board x ctx cs))
    (rows : Proof Δ (Shelf.valid k (header g).budget table (Generate.decode v₀).log (Generate.decode v₀).board log (size log) w ctx xs cs)) :
    Proof Δ (treeResult k g v₀ v₂ v₄ table pc x log w ctx cs) := by
  let N := (header g).budget
  let src := Generate.decode v₀
  let mid := Generate.decode v₂
  let dst := Generate.decode v₄
  let u := debit src.board
  let o := CollectRequest.anchorAt g (pt w (firstArg x))
  let z := Collection.ticket x ctx cs
  let v := width k src.board
  let f := colHole (firstArg x) (matrixAt x)
  have deny := Proof.conjRight (Proof.conjRight info)
  have paid := Proof.conjLeft (Proof.conjRight full)
  have cap := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight full))))
  have top := replaceBound (.refl _) (mapOne gradeCode
    (collectionKey (Δ := Δ) (firstArg x) (matrixAt x))) (withinSelf _)
  have hole := Support.Check.Origin.openNeg (Support.Check.Origin.unbind top)
  have cost := extendBound paid (incBound hole)
  have widthEq := (PairRows.secondKey left).eqTrans (mapOne .succ (mapOne .succ (firstKey step)))
  have early : Proof Δ (Env.live (atKey k N mid) (Env.obj (serviceFrame k src w x))) := by
    refine Env.saveLive _ (replaceBound widthEq.symmEq (.refl _) ?_)
      (replaceBound widthEq.symmEq (.refl _) ?_)
    · exact withinNext (withinNext (withinNext (withinNext (withinNext env))))
    · exact withinNext (withinNext (withinSelf (Ordinary.bump 3 v)))
  have two := PairRows.launchPair (f := f) table log pc right early (withinPrev cost)
  have data := Proof.conjRight ret
  have transfer := TableCopy.shift (dst₀ := dst) (v := Shelf.saved z) two
    (.conjLeft data) (.conjLeft (.conjRight data)) (withinPrev cap)
  have ctl := (History.Insertion.control (Δ := Δ) k N src.log u o (Permanent.level k u o)).eqTrans
    (Merge.controlEq (.refl u))
  have ptr := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (Proof.conjLeft (Proof.conjRight step)))))).eqTrans (rightField ctl)
  have tail := Proof.conjRight left
  have spend := Proof.conjRight (Proof.conjRight (Proof.conjRight tail))
  have start := (Proof.conjRight spend).eqTrans (ptr.eqTrans (Proof.conjLeft fuel))
  refine .conjIntro (Active.self 5 (.conjLeft transfer)) ?_
  exact Active.recover transfer (diagonal _ _ rows deny) (Saved.nextTime _ _ _ _ _ 0)
    (pin _ _ _ start) (Reserve.floor cost cap)

def answered (k : Nat) (g v₀ v₂ v₄ table pc x log labels w ctx cs : Term n) :=
  let src := Generate.decode v₀
  let mid := Generate.decode v₂
  let dst := Generate.decode v₄
  let N := (header g).budget
  let z := Collection.ticket x ctx cs
  let v := Shelf.saved z
  ReturnCode.answer k N table dst.log dst.board (serviceLog k N log pc w x src mid)
    (padLabels labels 7) (Nested.Right.moved k v w) (Collection.target x)
    (answerCode k N v (trip N z) log pc w (firstArg x) (matrixAt x) src mid)

def answer (pc labels : Term n)
    (step : Proof Δ (matchesRow (Generate.decode v₁)
      (History.Insertion.issue k (header g) (Generate.decode v₀) (CollectRequest.anchorAt g (pt w (firstArg x))))))
    (left : Proof Δ (pairData k g v₁ v₂))
    (right : Proof Δ (pairData k g v₂ v₃))
    (ret : Proof Δ (SetArrival.landed k g v₃ v₄ (Collection.ticket x ctx cs)))
    (env : Proof Δ (Env.live (width k (Generate.decode v₀).board) (Env.obj w)))
    (fuel : Proof Δ (Ordinary.entry (Generate.decode v₀).board (Travel.Funding.depth x)))
    (info : Proof Δ (Collection.facts w ctx x))
    (full : Proof Δ (Collection.funded k (header g).budget (Generate.decode v₀).log (Generate.decode v₀).board x ctx cs))
    (rows : Proof Δ (Shelf.valid k (header g).budget table (Generate.decode v₀).log (Generate.decode v₀).board log (size log) w ctx xs cs))
    (board : Proof Δ (Ledger.Floyd.boardClosed (snapshot k (Generate.decode v₄).log (Generate.decode v₄).board))) :
    Proof Δ (answered k g v₀ v₂ v₄ table pc x log labels w ctx cs) := by
  let src := Generate.decode v₀
  let v := Shelf.saved (Collection.ticket x ctx cs)
  let r := Ordinary.bump 2 (width k src.board)
  let h := Ordinary.bump 2 (size src.log)
  let j := firstArg x
  let c := matrixAt x
  have hit := activate pc step left right ret env fuel info full rows
  have fit := Proof.conjLeft (Proof.conjRight info)
  have child := Selected.rebind (Proof.conjRight hit) board
    (Selected.objects k v w r h (pair j c) 5) (TriggerDraw.collectionIndependent _ j fit)
  have tree := Nested.packObject .zero .zero (Proof.conjLeft hit) child
  have root := Parametric.relabel (.refl _) (collectionKey j c).symmEq (.refl _) tree
  exact ReturnCode.extract (.refl _) (.conjIntro root (Ledger.Physical.object (Edges.denial child)))
    (TreeCheck.object (Source.negative child))


end CollectionDelivery
end Permit
end Loaded
end SetBirth
end Outer
end Vault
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