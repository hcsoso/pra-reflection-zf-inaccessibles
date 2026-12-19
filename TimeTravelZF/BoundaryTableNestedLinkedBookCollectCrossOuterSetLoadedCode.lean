import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedJournal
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
namespace Journal
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 220

theorem readFrame (g : Term n) (j i : Nat) : read g (slotFrame j i) = slotFrame j i := by
  have e : read g Reindex.emptyFrame = Reindex.emptyFrame := by
    simp only [read,Reindex.emptyFrame,Env.packed,pair,Term.subst_binary,Term.subst_zero]
  simp only [slotFrame,readExtend,readOlder,e]

theorem readPut (g : Term n) (j i : Nat) (r : Request) (v l : Term 1) :
    read g (put j i r v l) = put j i r (read g v) (read g l) := by
  have e := readFrame g j i
  unfold read at *
  simp only [put,logged,Service.Least.Initial.newLog,e,OrdinaryCall.append,Links.target,
    Links.record,Links.number,sourceF,Links.fixedPart,Links.site,Annotation.origin,
    Annotation.pivot,counter,Annotation.left,Annotation.frame,Inputs.Archive.Ledger.entry,Annotation.page,
    Links.context,Annotation.deps,Links.notes,Links.children,Travel.snoc,Travel.size,
    Service.Least.Initial.memo,field,Env.packed,Env.nums,
    keyAtRoot,marker,priorBoard,tickAt,header,chargedBody,Target.body,Target.pair,parts,companions,Command.charge,Command.pointer,controls,hd,tl,dots0,graph0,marks0,fuel0,pin0,
    History.origin,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Permanent.tag,Target.savedPage,width,
    Grid.indices,Opening.Birth.roof,Annotation.encode,reference,Links.ref,ClosedUse.form,
    Env.obj,tagTerm,TreeScan.push,size,pair,fst,snd,Term.subst_one,Term.subst_zero,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,History.numberSubst]

theorem readGet (g : Term n) (j i : Nat) (r : Request) (v l : Term 1) :
    (get j i r v l).readAt g = get j i r (read g v) (read g l) := by
  have e := readFrame g j i
  unfold read at e
  simp only [get,entryAt,stamp,Service.Least.Initial.token,Item.readAt,read,e,
    pointer,Nested.record,packet,Travel.denial,Env.frozen,dest,Exit.branch,
    denialTree,TreeScan.node,Cert.header,Exit.neg,Service.Least.Initial.memo,field,Env.packed,Env.nums,
    keyAtRoot,marker,priorBoard,tickAt,header,chargedBody,Target.body,Target.pair,parts,companions,Command.charge,Command.pointer,controls,hd,tl,dots0,graph0,marks0,fuel0,pin0,
    History.origin,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Permanent.tag,Target.savedPage,width,
    Grid.indices,Opening.Birth.roof,Annotation.encode,reference,Links.ref,ClosedUse.form,
    Env.obj,tagTerm,TreeScan.push,size,pair,fst,snd,Term.subst_one,Term.subst_zero,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,History.numberSubst]

theorem readBook (g : Term n) (j : Nat) (v : Term 1) (h : Nat) :
    read g (book j v h) = book j (read g v) h := by
  induction h with
  | zero => exact Term.subst_zero _
  | succ h ih => rw [book,readPut,readPut,ih,book]

def cells : Nat → Term n
  | 0 => .zero
  | i+1 => snoc (snoc (cells i) .zero) .zero

def plan (j : Nat) : Services where
  entries i := pairAt j i (.var 0)
  log := book j (.var 0) (j+1)
  shelf := cells (j+1)

theorem logEq (g : Term n) (j : Nat) : read g (plan j).log = book j g (j+1) := by
  rw [plan,readBook]
  rfl

theorem responsesEq (g : Term n) (j i : Nat) :
    ((plan j).entries i).readAt g = pairAt j i g := by
  simp only [plan,pairAt,Responses.readAt,readGet,readPut,readBook]
  rfl

def supply (j : Nat) (a tape : Term n) (i : Nat) (hi : i ≤ j) :
    Proof Δ (requests j (plan j) a tape i) := by
  unfold requests
  dsimp only
  rw [logEq,responsesEq]
  exact installed _ _ _ _ _ _ (by omega) (Nat.le_refl _)

end Journal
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
