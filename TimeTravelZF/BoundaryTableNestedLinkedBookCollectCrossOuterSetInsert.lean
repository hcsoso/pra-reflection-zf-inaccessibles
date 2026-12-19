import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetCollect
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

open Path.Retain
open ProofTree (inactive)

def order (G : TagReturn.Guard) (s y i j : Term n) :
    let f := joinCode 2 i j
    Proof Δ (Parametric.valid G.op .zero .zero s .zero y f TriggerDraw.atom (Depth.atom y f TriggerDraw.atom)) :=
  Parametric.make (.conjIntro (G.positive (by decide))
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def wrap (G : TagReturn.Guard) (j l : Term n) (self : Proof Δ (Travel.Agreement.agrees s u u))
    (ok : Proof Δ (Parametric.valid G.op .zero .zero s .zero (Env.extended false w u) (Active.inner c) x z)) :
    Proof Δ (Parametric.valid G.op .zero .zero s .zero w (.unary TriggerKeys.insertKey (pair j (pair l c)))
      (Edges.proofValue u x) (Edges.proofCode w u j l c x z)) := by
  let env := Env.extended false w u
  have lower := order G (Δ := Δ) s env (plus j .one) .zero
  have upper := order G (Δ := Δ) s env .zero (plus l .one)
  have both := TagReturn.combine (k := G) .zero lower (TagReturn.combine (k := G) .zero upper ok)
  exact Parametric.relabel (.refl _) (Support.Check.Origin.insertKey j l c).symmEq (.refl _)
    (TagReturn.packObject (k := G) .zero .zero self both)


def insertHead (pre : Proof Δ (Selected.entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs)) :
    let g := SourceBudget.input k a
    let dst := Batch.Mixed.now k (Block.policyAt k init rest decide) g (Ordinary.bump 4 i)
    let q := Term.binary (ReturnCode.direct k) g (Block.exitCode k init rest decide g i)
    Proof Δ (both k (snapshot k dst.log dst.board) (Nested.Right.moved k (Shelf.saved (keyAt x ctx cs)) w)
      (targetAt x) (fst (snd (snd q))) (snd (snd (snd q)))) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let z := keyAt x ctx cs
  let v := Shelf.saved z
  let q := trip (header g).budget z
  let reg := fun m => Batch.Mixed.reg k pol g (Ordinary.bump m i)
  have done := Selected.play pre
  have pairTrees := Selected.activate pc pre
  let src := Batch.Mixed.now k pol g i
  let r := Permanent.width k src.board
  let h₀ := size src.log
  let c := bodyArg x
  have fit := Selected.scope pre
  have board := Selected.closed (.conjLeft (.conjRight done))
  have lft := Selected.rebind (Proof.conjLeft (Proof.conjRight pairTrees)) board (Selected.objects k v w r h₀ c 3)
    (TriggerDraw.leftIndependent _ fit)
  have rgt := Selected.rebind (Proof.conjRight (Proof.conjRight pairTrees)) board (Selected.objects k v w r h₀ c 4)
    (TriggerDraw.rightIndependent _ fit)
  have self := Active.self 3 (Proof.conjLeft (Proof.conjLeft pairTrees))
  have first := Left.ReserveCheck.onFirst (Proof.conjLeft done)
  have second := Left.ReserveCheck.onSecond (Proof.conjLeft (Proof.conjLeft (Proof.conjRight done))) first
  have one := issue (insertTicket k 2 (by decide) (header g).budget pc w r c h₀
    (Batch.Mixed.now k pol g (.unary .succ i)) first) lft
  have two := issue (insertTicket k 3 (by decide) (header g).budget pc w r c h₀
    (Batch.Mixed.now k pol g (Ordinary.bump 2 i)) second) rgt
  have l := wrap Left.ReserveCheck.packetGuard (firstArg x) (secondArg x) self
    (TagReturn.combine (k := Left.ReserveCheck.packetGuard) .zero (.conjLeft one) (.conjLeft two))
  have r₂ := wrap (Check.packetGuard k) (firstArg x) (secondArg x) self
    (TagReturn.combine (k := Check.packetGuard k) .zero (.conjRight one) (.conjRight two))
  have h₂ := Proof.conjRight (Proof.conjRight done)
  have read := (mapTwo (ReturnCode.direct k) (Proof.refl g) (Proof.conjLeft h₂)).eqTrans
    (ReturnCode.directEq k g (reg 0) (reg 1) (reg 2) v q log pc w (bodyArg x)
      (firstArg x) (secondArg x) (reg 4) (reg 3) (pt w (firstArg x)) (Block.sendLink z)
      (Support.Check.Origin.label (bodyArg x) (Env.obj w)) y)
  have payload := rightField (rightField read)
  exact rename (.refl _) (leftField payload).symmEq (rightField payload) (.conjIntro l r₂)


def insertGuards
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (safe : Proof Δ (Branch.guards k (Block.policyAt k init rest decide) a i table log labels tape
      w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)) :
    let g := SourceBudget.input k a
    let pol := Block.policyAt k init rest decide
    let src := Batch.Mixed.now k pol g i
    let c := bodyArg x
    let L := labelsAfter labels w c
    let H := padLabels tape 7
    let z := keyAt x ctx cs
    let pool := padLabels shelf 2
    let q := Term.binary (ReturnCode.direct k) g (Block.exitCode k init rest decide g i)
    Proof Δ (Branch.guards k pol a (Ordinary.bump 4 i) table (finalLog k pol g i log pc w c src)
      L H (ProofTree.Context.resume (note z)) pool (TreeScan.push (source z) (savedCtx z))
      (TreeScan.push (fst (snd (snd q))) (savedXs z))
      (TreeScan.push (returnTree k z w (targetAt x) q) (savedTrees pool z))) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  have args := Book.enter pre (Book.enable pre en)
  have input := Prepare.enter (Prepare.realize args)
  have done := Selected.resume input
  have path := Proof.conjLeft (Proof.conjLeft done)
  have run := Proof.conjLeft (Proof.conjRight path)
  have caller := Proof.conjRight (Proof.conjRight done)
  have neg := Selected.evidenceAt input path
  have land := Selected.arrive (policy := pol) (g := g) (i := Ordinary.bump 3 i) (Proof.conjRight neg)
    (Proof.conjLeft neg) (Proof.conjRight (Proof.conjRight run))
    (Proof.conjLeft caller) (Proof.conjLeft (Proof.conjRight caller))
  have ready := Proof.conjLeft pre
  have rows := Proof.conjLeft (Proof.conjRight (Proof.conjRight ready))
  have site := Proof.conjLeft (Proof.conjRight ready)
  have width := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight site))))
  have keys := Source.scan en width
  have deny := Proof.conjRight (Proof.conjRight (Proof.conjRight keys))
  have call := Proof.conjLeft (Proof.conjRight (Shelf.fromContext rows deny))
  have same := Proof.conjLeft (Proof.conjRight call)
  have head := insertHead input
  have cells := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight safe))))))
  exact finish (q := .binary (ReturnCode.direct k) g (Block.exitCode k init rest decide g i))
    (insertFunds pre safe en) (insertTail input (.conjLeft (.conjRight pre)) cells) (.conjLeft land)
    (Mobile.insertClear x) same (.conjLeft head) (.conjRight head)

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
