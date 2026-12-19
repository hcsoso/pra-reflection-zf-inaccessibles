import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectPositive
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

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace LocalPair
open Path.Retain
variable {level₀ : Term n}

def levelOf (t : Term n) := pt (Annotation.frame t) .one
def readSlot : Program 3 := Test.term (levelOf (note (selectedKey (.var 0) (.var 1) (.var 2))))

def readSlotEq (ctx cs f : Term n) :
    Proof Δ (.eq (.ternary readSlot ctx cs f) (levelOf (note (selectedKey ctx cs f)))) := by
  let σ := Generate.triple ctx cs f
  have e := Test.termEq (Δ := Δ) σ (levelOf (note (selectedKey (.var 0) (.var 1) (.var 2))))
  simp only [levelOf,pt,Env.obj,selectedKey,note,noteAt,Cert.pointer,Cert.details,
    Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,Annotation.frame,hd,Term.numeral,Term.subst_one,Term.subst_zero,fst,snd,
    Term.subst_binary,Term.subst_unary,Term.subst] at e
  exact e

def slotCode : Program 1 :=
  let L := fun p : Program 1 => Program.leftCode.apply₁ p
  let R := fun p : Program 1 => Program.rightCode.apply₁ p
  let body := R (L (R (R (.proj 0))))
  let args := L (R body)
  readSlot.apply₃ (L args) (R args) (L body)

def slotEq (v ctx cs f log shelf origin : Term n) :
    Proof Δ (.eq (.unary slotCode (Service.request v ctx cs f log shelf origin)) (levelOf (note (selectedKey ctx cs f)))) := by
  let q := Service.request v ctx cs f log shelf origin
  let σ : Fin 1 → Term n := Fin.cases q Fin.elim0
  have id : Proof Δ (.eq (.app (.proj 0) σ) q) := .equation (.proj 0 σ)
  have code := (unaryComp .rightCode _ σ id).eqTrans (pairFields.right _ _)
  have data := (unaryComp .rightCode _ σ code).eqTrans (pairFields.right _ _)
  have call := (unaryComp .leftCode _ σ data).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ σ call).eqTrans (pairFields.right _ _)
  have key := (unaryComp .leftCode _ σ body).eqTrans (pairFields.left _ _)
  have kids := (unaryComp .rightCode _ σ body).eqTrans (pairFields.right _ _)
  have args := (unaryComp .leftCode _ σ kids).eqTrans (pairFields.left _ _)
  have left := (unaryComp .leftCode _ σ args).eqTrans (pairFields.left _ _)
  have right := (unaryComp .rightCode _ σ args).eqTrans (pairFields.right _ _)
  exact (ternaryComp readSlot _ _ _ σ left right key).eqTrans (readSlotEq _ _ _)


def ticket : Program 3 :=
  Batch.Mixed.wrap (Command.doubleCode.apply₂ regPart (slotCode.apply₁ queuePart))

def actual (i v g z ctx cs f log shelf origin : Term n) :
    let q := Service.request z ctx cs f log shelf origin
    let w := ProofTree.Context.resume (note (selectedKey ctx cs f))
    Proof Δ (.eq (.ternary ticket i (pair v q) g)
      (Batch.Mixed.original (Command.issuePair (Generate.decode v).board (pt w .one)))) := by
  let q := Service.request z ctx cs f log shelf origin
  let σ := Generate.triple i (pair v q) g
  let t := note (selectedKey ctx cs f)
  have frame := Proof.conjLeft (ProofTree.Context.branchEnv (Δ := Δ) (counter t) (Annotation.frame t))
  have idx := (slotEq (Δ := Δ) z ctx cs f log shelf origin).eqTrans (mapTwo getDefault frame.symmEq (.refl _))
  have eq := (binaryComp Command.doubleCode regPart _ σ
    (regEq (Δ := Δ) i g (.refl _))
    ((unaryComp slotCode queuePart σ (queueEq i g (.refl _))).eqTrans idx)).eqTrans
      (Command.doubleCodeEq _ _)
  exact (Batch.Mixed.wrapEq _ _ _ _).eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) eq))

def dispatchAt (k : Nat) (other : Program 3) := send k (route 8 ticket (route 9 (Cutting.ticket k) other))

def sendLocal (k : Nat) (rest : Program 3) :=
  Service.Regular.Initial.send k (Call.minEmit k (dispatchAt k (Driver.dispatch k)))
    (switchAt 20 Block.roofTicket rest)

def firstCommand (k : Nat) (init : Program 1) (rest decide : Program 3)
    (i g z ctx cs f log shelf origin : Term n)
    (queue : Proof Δ (.eq (Block.queued k init (Service.emitAt k (sendLocal k rest)) decide g i)
      (Service.request z ctx cs f log shelf origin)))
    (mode₀ : Proof Δ (.eq (Service.mode (note (selectedKey ctx cs f))) (.numeral 8))) :
    let pol := Block.policyAt k init (Service.emitAt k (sendLocal k rest)) decide
    Proof Δ (atPair k pol g i (pt (ProofTree.Context.resume (note (selectedKey ctx cs f))) .one)) := by
  let v := Batch.Mixed.reg k (Block.policyAt k init (Service.emitAt k (sendLocal k rest)) decide) g i
  let other := dispatchAt k (Driver.dispatch k)
  let tail := switchAt 20 Block.roofTicket rest
  let final₀ := switchAt 17 Block.roofTicket
    (switchAt 4 (Service.Regular.Initial.choose Service.Regular.Initial.reset tail) tail)
  have mode := (Service.modeEq z ctx cs f log shelf origin).eqTrans mode₀
  have out := Proof.conjLeft (Controller.output queue)
  have first := out.eqTrans (Service.Regular.trigger k (Call.minEmit k other)
    (Service.Regular.Refill.roof final₀) _ _ _ _)
  have skip := first.eqTrans (Service.Regular.skip (d := 6) (Service.Regular.resetAt k)
    (Call.minEmit k other) i v g mode)
  have next := skip.eqTrans (Service.Least.Routing.skipTwo (d := 5) _ _ _ _ _ mode)
  have six := next.eqTrans (miss (Permit.ticket k) (route 7 Block.roofTicket (route 8 ticket (route 9 (Cutting.ticket k) (Driver.dispatch k))))
    i v g (d := 6) (d' := 8) (by decide) mode)
  have seven := six.eqTrans (miss Block.roofTicket (route 8 ticket (route 9 (Cutting.ticket k) (Driver.dispatch k)))
    i v g (d := 7) (d' := 8) (by decide) mode)
  exact (seven.eqTrans (hit _ _ i v g mode)).eqTrans (actual _ _ _ _ _ _ _ _ _ _)

end LocalPair
end Collect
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
