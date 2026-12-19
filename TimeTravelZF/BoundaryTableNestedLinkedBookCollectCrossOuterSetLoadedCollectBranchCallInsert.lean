import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBranchCallAudits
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

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace SetCall
open Travel.Agreement.Occurrence
set_option maxHeartbeats 650000

def insertStep
    (old : Proof Δ (branchAt k init rest fallback scanner a i table pc x log labels tape w shelf ctx xs cs))
    (en : Proof Δ (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)) :
    let t := SetBirth.insertAt k init (Service.emitAt k (emitCode k rest)) (Service.update k (updateCode k fallback))
      a i tape pc x log labels w shelf ctx cs
    Proof Δ (register k init rest fallback scanner a table t) := by
  have pre := ready old
  have cargo := Proof.conjLeft (Proof.conjLeft old)
  have deep := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight cargo)))
  have guard := Adapted.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.insertGuards pre (.conjRight (.conjLeft old)) en
  have done := Proof.impElim (Proof.impElim (Proof.impElim
    (Adapted.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.ArithmeticReturn.insertProof
      a i table pc x log labels w shelf ctx xs cs _) pre) en) deep
  have audit := insertAudit pre (.conjLeft (.conjRight old)) en
  exact close (rest := rest) (fallback := fallback) (.conjLeft done) (.conjRight done) guard audit

namespace InsertCode

def compute (k : Nat) (init : Program 1) (rest fallback : Program 3) (a u : Term n) :=
  let t := snd (snd u)
  insertAt k init (Service.emitAt k (emitCode k rest))
    (Service.update k (updateCode k fallback)) a (fst u) (fst (snd u))
    (fst (Replay.headPair t)) (snd (Replay.headPair t)) (fst (Replay.books t)) (fst t)
    (fst (Replay.data t)) (snd (Replay.books t)) (fst (Replay.inputs t))
    (fst (Replay.evidence t))

def runCode (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (compute k init rest fallback (.var 0) (.var 2))

theorem computeSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback : Program 3) (a u : Term n) :
    (compute k init rest fallback a u).subst σ = compute k init rest fallback (a.subst σ) (u.subst σ) := by
  unfold compute insertAt
  dsimp only
  rw [← inputSubst]
  simp only [Branch.pack,Replay.pack,Replay.headPair,Replay.data,Replay.inputs,Replay.books,Replay.evidence,
    Batch.Mixed.reg,Batch.Mixed.now,Block.exitCode,Block.queued,Ordinary.bump,padLabels,Travel.snoc,
    TreeScan.push,TreeScan.argument,TreeScan.instr,TreeScan.fields,hd,tl,pair,fst,snd,tagged,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,numberSubst,Term.subst_one,
    firstArg,Shelf.source,note,savedCtx,savedXs,savedTrees,Annotation.left,counter,ProofTree.Context.resume,
    returnTree,Path.Retain.rebuild,Nested.Right.moved,Shelf.saved,selectedKey,finalLog,bodyArg,
    Selected.keyAt,targetAt,labelsAfter,secondArg,nextLog,specialNote,specialRef,triggerFrame,Env.saved,header,
    decode,width,debit,size,Decode.branch,Support.Check.Origin.label,Env.obj,Env.nums,Env.get,
    Env.packed,Annotation.deps,noteAt,refAt,sourceF,Links.context,address,Links.target,Links.ref,
    Annotation.encode,OrdinaryCall.append,Cert.pointer,Inputs.pick,Exit.neg,tagTerm,Path.pack,
    Path.run,Path.runAt,Path.addr,Path.radius,Grid.indices,Support.Check.Origin.leftHole,Support.Check.Origin.rightHole,
    Merge.translated,Merge.count,Series.handle,Series.body,Series.logAt,time,Prefix.Check.body,
    Generate.decode,Cert.details,Controller.saved,Controller.run,Exit.branch,Links.number,Links.children,Links.notes,Annotation.page,Inputs.Archive.Ledger.entry,
    inputSubst,Birth.roof,Series.stage,Annotation.frame,Exit.pos,Links.record,plus,Links.fixedPart,
    Links.site,Annotation.origin,Annotation.pivot,Path.limit,targetJoin,joinCode,Support.Check.Origin.insMatrix,
    Prefix.Check.entries,mapped,parts,controls,Series.flag,afterBirth,enlarged,Permanent.glue,
    Permanent.arrows,roofLabel,savedPage,chargedBody,Target.body,Target.pair,companions,charge,
    Command.pointer]

def runEq (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (runCode k init rest fallback) a j u) (compute k init rest fallback a u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (compute k init rest fallback (.var 0) (.var 2))
  rw [computeSubst] at h
  exact h

def advance (old : Proof Δ (register k init rest fallback scanner a table u))
    (ok : Proof Δ (ruleAt (Leaf.rule 18 Leaf.insertKeys) scanner u)) :
    Proof Δ (Reentry.advanced k init rest fallback scanner a table u (compute k init rest fallback a u)) := by
  have top := Proof.refl (Δ := Δ) (compute k init rest fallback a u)
  refine .conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinNext (withinNext (withinNext (withinSelf _)))))
  exact insertStep old ok

def handler : DispatchAll.Handler k init rest fallback scanner where
  gate := ruleGate (Leaf.rule 18 Leaf.insertKeys) scanner
  program := runCode k init rest fallback
  correct := by
    intro m Γ a table j t old _ hit
    exact DispatchAll.transport (runEq k init rest fallback a j t)
      (advance old ((detect (Leaf.rule 18 Leaf.insertKeys) scanner t).take hit))

end InsertCode

end SetCall

end Reentry
end Shared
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
