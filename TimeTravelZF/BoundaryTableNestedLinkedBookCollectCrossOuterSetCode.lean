import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetStep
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

namespace InsertCode
def compute (k : Nat) (init : Program 1) (rest fallback : Program 3) (a u : Term n) :=
  let t := snd (snd u)
  insertAt k init (Service.emitAt k (Call.requestAt k (Driver.dispatch k) (Driver.tailAt k rest)))
    (Service.update k (Call.responseAt k (Driver.response k) (decision k fallback))) a (fst u) (fst (snd u))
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
    firstArg,source,note,savedCtx,savedXs,savedTrees,Annotation.left,counter,ProofTree.Context.resume,
    returnTree,Path.Retain.rebuild,Nested.Right.moved,Shelf.saved,selectedKey,finalLog,bodyArg,
    keyAt,targetAt,labelsAfter,secondArg,nextLog,specialNote,specialRef,triggerFrame,Env.saved,header,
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
    pointer]

def runEq (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (runCode k init rest fallback) a j u) (compute k init rest fallback a u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (compute k init rest fallback (.var 0) (.var 2))
  rw [computeSubst] at h
  exact h

def advance (old : Proof Δ (atBranch k init rest fallback scanner a table u))
    (ok : Proof Δ (ruleAt (Leaf.rule 18 Leaf.insertKeys) scanner u)) :
    Proof Δ (advanced k init rest fallback scanner a table u (compute k init rest fallback a u)) := by
  have top := Proof.refl (Δ := Δ) (compute k init rest fallback a u)
  refine .conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinNext (withinNext (withinNext (withinSelf _)))))
  exact insertStep (.conjLeft old) (.conjRight old) ok

def handler : Handler k init rest fallback scanner where
  gate := ruleGate (Leaf.rule 18 Leaf.insertKeys) scanner
  program := runCode k init rest fallback
  correct := by
    intro m Γ a table j t old _ hit
    exact transport (runEq k init rest fallback a j t)
      (advance old ((detect (Leaf.rule 18 Leaf.insertKeys) scanner t).take hit))

def law (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table j u : Term n) :=
  Formula.imp (atBranch k init rest fallback scanner a table u)
    (.imp (enabledAt (ruleGate (Leaf.rule 18 Leaf.insertKeys) scanner) u)
      (advanced k init rest fallback scanner a table u (.ternary (runCode k init rest fallback) a j u)))

def inPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (law k init rest fallback scanner (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (transport (runEq k init rest fallback (.var 3) (.var 1) (.var 0))
    (advance (k := k) (init := init) (rest := rest) (fallback := fallback) (scanner := scanner)
      (a := .var 3) (table := .var 2) (u := .var 0) (.logical (.premise (.succ .zero)))
      ((detect (Leaf.rule 18 Leaf.insertKeys) scanner (.var 0)).take (.logical (.premise .zero))))))

end InsertCode

namespace CollectCode
def compute (k : Nat) (init : Program 1) (rest fallback : Program 3) (a u : Term n) :=
  let t := snd (snd u)
  collectAt k init (Service.emitAt k (Call.requestAt k (Driver.dispatch k) (Driver.tailAt k rest)))
    (Service.update k (Call.responseAt k (Driver.response k) (decision k fallback))) a (fst u) (fst (snd u))
    (fst (Replay.headPair t)) (snd (Replay.headPair t)) (fst (Replay.books t)) (fst t)
    (fst (Replay.data t)) (snd (Replay.books t)) (fst (Replay.inputs t))
    (fst (Replay.evidence t))

def runCode (k : Nat) (init : Program 1) (rest fallback : Program 3) : Program 3 :=
  Inputs.Test.term (compute k init rest fallback (.var 0) (.var 2))

theorem computeSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (init : Program 1)
    (rest fallback : Program 3) (a u : Term n) :
    (compute k init rest fallback a u).subst σ = compute k init rest fallback (a.subst σ) (u.subst σ) := by
  unfold compute collectAt logAt
  dsimp only
  rw [← inputSubst]
  simp only [Branch.pack,Replay.pack,Replay.headPair,Replay.data,Replay.inputs,Replay.books,Replay.evidence,
    Batch.Mixed.reg,Batch.Mixed.now,Block.exitCode,Block.queued,Ordinary.bump,padLabels,Travel.snoc,
    TreeScan.push,TreeScan.argument,TreeScan.instr,TreeScan.fields,hd,tl,pair,fst,snd,tagged,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,numberSubst,Term.subst_one,
    firstArg,source,note,savedCtx,savedXs,savedTrees,Annotation.left,counter,ProofTree.Context.resume,
    returnTree,Path.Retain.rebuild,Nested.Right.moved,Shelf.saved,selectedKey,serviceLog,Collection.ticket,
    Collection.target,matrixAt,serviceFrame,nextLog,specialNote,specialRef,triggerFrame,Env.saved,header,
    decode,width,debit,size,Decode.branch,Env.obj,Env.nums,Env.get,Env.packed,Annotation.deps,
    noteAt,refAt,sourceF,Links.context,address,Links.target,Links.ref,Annotation.encode,OrdinaryCall.append,
    Cert.pointer,Inputs.pick,Exit.neg,tagTerm,Path.pack,Path.run,Path.runAt,Path.addr,Path.radius,
    Grid.indices,Support.Check.Origin.colHole,Merge.translated,Merge.count,Series.handle,Series.body,
    Series.logAt,time,Prefix.Check.body,Generate.decode,Cert.details,Controller.saved,Controller.run,
    Exit.branch,Links.number,Links.children,Links.notes,Annotation.page,Inputs.Archive.Ledger.entry,inputSubst,Birth.roof,Series.stage,Annotation.frame,Exit.pos,
    Links.record,plus,Links.fixedPart,Links.site,Annotation.origin,Annotation.pivot,Path.limit,
    targetJoin,joinCode,Support.Check.Origin.colMatrix,Prefix.Check.entries,mapped,parts,controls,
    Series.flag,afterBirth,enlarged,Permanent.glue,Permanent.arrows,roofLabel,savedPage,chargedBody,
    Target.body,Target.pair,companions,charge,pointer]

def runEq (k : Nat) (init : Program 1) (rest fallback : Program 3) (a j u : Term n) :
    Proof Δ (.eq (.ternary (runCode k init rest fallback) a j u) (compute k init rest fallback a u)) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Generate.triple a j u)
    (compute k init rest fallback (.var 0) (.var 2))
  rw [computeSubst] at h
  exact h

def advance (old : Proof Δ (atBranch k init rest fallback scanner a table u))
    (ok : Proof Δ (ruleAt Replace.rule scanner u)) :
    Proof Δ (advanced k init rest fallback scanner a table u (compute k init rest fallback a u)) := by
  have top := Proof.refl (Δ := Δ) (compute k init rest fallback a u)
  refine .conjIntro ?_ (replaceBound (leftField top).symmEq (.refl _) (withinNext (withinNext (withinNext (withinSelf _)))))
  exact collectStep (.conjLeft old) (.conjRight old) ok

def handler : Handler k init rest fallback scanner where
  gate := ruleGate Replace.rule scanner
  program := runCode k init rest fallback
  correct := by
    intro m Γ a table j t old _ hit
    exact transport (runEq k init rest fallback a j t)
      (advance old ((detect Replace.rule scanner t).take hit))

def law (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) (a table j u : Term n) :=
  Formula.imp (atBranch k init rest fallback scanner a table u)
    (.imp (enabledAt (ruleGate Replace.rule scanner) u)
      (advanced k init rest fallback scanner a table u (.ternary (runCode k init rest fallback) a j u)))

def inPRA (k : Nat) (init : Program 1) (rest fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (law k init rest fallback scanner (.var 3) (.var 2) (.var 1) (.var 0)))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (transport (runEq k init rest fallback (.var 3) (.var 1) (.var 0))
    (advance (k := k) (init := init) (rest := rest) (fallback := fallback) (scanner := scanner)
      (a := .var 3) (table := .var 2) (u := .var 0) (.logical (.premise (.succ .zero)))
      ((detect Replace.rule scanner (.var 0)).take (.logical (.premise .zero))))))

end CollectCode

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
