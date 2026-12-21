import TimeTravelZF.CertificateSessionReturnHeads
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


namespace InsertGuard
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

open Path.Retain
open ProofTree (inactive)

open Left in
def onSecond (step : Proof Δ (pairData k g v₁ v₂))
    (h : Proof Δ (markedAt (Generate.decode v₁).board x)) :
    Proof Δ (markedAt (Generate.decode v₂).board x) := by
  let src := Generate.decode v₁
  have eq := Proof.conjLeft (Proof.conjRight step)
  exact changeMem (marksEq eq) (inSeries k (header g).budget src.log 2 h)

def result (k : Nat) (g v₀ v₁ v₂ v₃ v₄ log pc w x ctx cs y : Term n) :=
    let z := Selected.keyAt x ctx cs
    let dst := Generate.decode v₄
    let c := bodyArg x
    let code := ReturnCode.packed v₄ v₃ v₂ v₁ (pt w (firstArg x)) (Block.sendLink z)
      (Support.Check.Origin.label c (Env.obj w)) v₀ (Shelf.saved z) (trip (header g).budget z)
      log pc w c (firstArg x) (secondArg x) y
    let q := Term.binary (ReturnCode.direct k) g code
    SetBirth.both k (snapshot k dst.log dst.board) (Nested.Right.moved k (Shelf.saved z) w)
      (targetAt x) (fst (snd (snd q))) (snd (snd (snd q)))

def derive (y : Term n)
    (step : Proof Δ (matchesRow (Generate.decode v₁)
      (History.Insertion.issue k (header g) (Generate.decode v₀) (pt w (firstArg x)))))
    (left : Proof Δ (pairData k g v₁ v₂))
    (pairTrees : Proof Δ (InsertRows.trees k g v₀ v₁ v₂ v₄ (Selected.keyAt x ctx cs) table log pc w (bodyArg x)))
    (fit : Proof Δ (fitsAt d (bodyArg x)))
    (board : Proof Δ (Ledger.Floyd.boardClosed (snapshot k (Generate.decode v₄).log (Generate.decode v₄).board))) :
    Proof Δ (result k g v₀ v₁ v₂ v₃ v₄ log pc w x ctx cs y) := by
  let z := Selected.keyAt x ctx cs
  let v := Shelf.saved z
  let q := trip (header g).budget z
  let src := Generate.decode v₀
  let r := Permanent.width k src.board
  let h₀ := size src.log
  let c := bodyArg x
  have lft := Selected.rebind (Proof.conjLeft (Proof.conjRight pairTrees)) board (Selected.objects k v w r h₀ c 3)
    (TriggerDraw.leftIndependent _ fit)
  have rgt := Selected.rebind (Proof.conjRight (Proof.conjRight pairTrees)) board (Selected.objects k v w r h₀ c 4)
    (TriggerDraw.rightIndependent _ fit)
  have self := Active.self 3 (Proof.conjLeft (Proof.conjLeft pairTrees))
  have first := Left.ReserveCheck.onFirst step
  have second := onSecond left first
  have one := SetBirth.issue (insertTicket k 2 (by decide) (header g).budget pc w r c h₀
    (Generate.decode v₁) first) lft
  have two := SetBirth.issue (insertTicket k 3 (by decide) (header g).budget pc w r c h₀
    (Generate.decode v₂) second) rgt
  have l := wrap Left.ReserveCheck.packetGuard (firstArg x) (secondArg x) self
    (TagReturn.combine (k := Left.ReserveCheck.packetGuard) .zero (.conjLeft one) (.conjLeft two))
  have r₂ := wrap (Check.packetGuard k) (firstArg x) (secondArg x) self
    (TagReturn.combine (k := Check.packetGuard k) .zero (.conjRight one) (.conjRight two))
  have read := ReturnCode.directEq (Δ := Δ) k g v₀ v₁ v₂ v q log pc w (bodyArg x)
      (firstArg x) (secondArg x) v₄ v₃ (pt w (firstArg x)) (Block.sendLink z)
      (Support.Check.Origin.label (bodyArg x) (Env.obj w)) y
  have payload := rightField (rightField read)
  exact SetBirth.rename (.refl _) (leftField payload).symmEq (rightField payload) (.conjIntro l r₂)


end InsertGuard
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