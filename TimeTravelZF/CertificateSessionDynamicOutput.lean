import TimeTravelZF.CertificateSessionModeCapacity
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

namespace DynamicOutput
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open TimeTravelZF.Arithmetic.Certificate.Parameter

/-- The fuel and the running policy are independent program parameters.
    All four machines read the restart register, including the handle used by the graph response. -/
def successor (d₀ : Case) (k : Nat) (fuel : Program 1) (pol : Program 3)
    (a i log labels tape shelf args certs f : Term n) : Output n :=
  let g := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.packed fuel k a
  let N := (header g).budget
  let m := Term.unary .succ i
  let src := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now k pol g m
  let t := note (selectedKey args certs f)
  let x := valueAt k N args certs f
  let c := Shelf.returnedTree k N args certs f
  let v := receiverFrame t x
  let u := ProofTree.Context.resume t
  match d₀ with
  | .roof =>
    let y := width k src.board
    ⟨Ordinary.bump 2 i, log, padLabels labels 1, padLabels tape 1, v, shelf,
      goalAt, nextVals v y x, nextCerts v y c⟩
  | .collection =>
    let z := frameAt k N args certs f
    ⟨Ordinary.bump 2 i, GraphReply.journal k N log z src, padLabels labels 2, padLabels tape 2,
      z, snoc shelf .zero, GraphReply.goal, GraphReply.valuesAt k N log z x src,
      GraphReply.certsAt k N log z c src⟩
  | .graph =>
    let q := Series.handle k N src.log (debit src.board) (pt u .one) 1
    let z := Env.extended false v q
    let mid := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now k pol g (Ordinary.bump 2 i)
    ⟨Ordinary.bump 3 i, LocalPair.journal k N log z mid, padLabels (padLabels labels 2) 2,
      padLabels (padLabels tape 2) 2, v, snoc shelf .zero, LocalPair.goal,
      LocalPair.valuesAt k N log v q x mid, LocalPair.certsAt k N log v q c mid⟩
  | .counter =>
    ⟨Ordinary.bump 3 i, log, snoc labels .zero, snoc tape .zero,
      CounterReturn.recipient k src.board u (pointX x), shelf, form (rawAnswer 0 1 2),
      CounterReturn.valuesAt k N src.log src.board u x c,
      CounterReturn.certsAt k N src.log src.board u x c⟩

def compute (d₀ : Case) (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :=
  (successor d₀ k fuel pol a (clock t) (fst (papers t)) (snd (papers t))
    (fst (localData t)) (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t))))).encode (snd (snd (snd (clauses t))))

def machine (d₀ : Case) (k : Nat) (fuel : Program 1) (pol : Program 3) : Program 2 :=
  Inputs.Test.term (compute d₀ k fuel pol (.var 0) (.var 1))

set_option linter.unusedSimpArgs false
open Path.Retain
theorem roofSubst (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    (compute .roof k fuel pol (.var 0) (.var 1)).subst (Path.binaryArgs a t) =
      compute .roof k fuel pol a t := by
  have oneArg : (Fin.cases (motive := fun _ : Fin 2 => Term n) a (fun i => Fin.cases t Fin.elim0 i) 1) = t := rfl
  simp only [oneArg,compute,successor,Output.encode,Left.Register.pack,clock,papers,localData,clauses,
    packedSub,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.reg,Ordinary.bump,padLabels,Path.binaryArgs,nextVals,
    Service.Least.Output.substRequest,Service.Least.two,nextCtx,nextCerts,goalAt,valueAt,receiverFrame,
    proofOfRoof,Item.bothAt,Item.packAt,pairTree,objectTree,atomic,orderAtom,roofItem,Depth.atom,
    Cert.Vault.pathArg,joinCode,ClosedUse.form,evidencePair,TreeScan.node,Cert.header,Exit.neg,
    TreeScan.push,Shelf.returnedTree,Shelf.target,Shelf.source,Shelf.liveOwner,Nested.Right.moved,
    ProofTree.Context.owner,ProofTree.Context.resume,val,selectedKey,note,noteAt,savedXs,savedTrees,
    address,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,Cert.pointer,Cert.details,Inputs.pick,
    Exit.pos,Env.get,Shelf.saved,trip,ChoiceBatch.pasteData,Merge.dot,Travel.fields,levelAt,
    Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,indices,Path.Retain.rebuild,
    Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,plus,Nested.Right.run,Env.packed,
    Env.extended,Env.nums,Merge.translated,Merge.count,size,hd,tl,lhs,rhs,header,Generate.decode,
    debit,chargedBody,Target.body,Target.pair,parts,companions,charge,Command.pointer,controls,
    Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,roofLabel,time,Prefix.Check.body,
    Prefix.Check.entries,mapped,afterBirth,enlarged,Permanent.glue,Permanent.arrows,Permanent.tag,
    Target.savedPage,width,Grid.indices,Opening.Birth.roof,Annotation.encode,reference,Links.ref,
    record,packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,OrdinaryCall.append,Links.target,
    Links.record,Links.number,sourceF,Links.fixedPart,Links.site,Annotation.origin,Annotation.pivot,
    counter,Annotation.left,Annotation.frame,Ledger.entry,Annotation.page,Links.context,Annotation.deps,
    Links.notes,Links.children,Travel.snoc,Travel.size,tagTerm,pair,fst,snd,Term.subst_one,
    Term.subst_zero,Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,
    Fin.cases_zero]
  all_goals rfl

open GraphReply in
theorem collectionSubst (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    (compute .collection k fuel pol (.var 0) (.var 1)).subst (Path.binaryArgs a t) =
      compute .collection k fuel pol a t := by
  have oneArg : (Fin.cases (motive := fun _ : Fin 2 => Term n) a (fun i => Fin.cases t Fin.elim0 i) 1) = t := rfl
  simp only [oneArg,compute,successor,Output.encode,Left.Register.pack,clock,papers,localData,clauses,
    packedSub,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.reg,Ordinary.bump,padLabels,Path.binaryArgs,GraphReply.valuesAt,
    GraphReply.goal,question,frameAt,certsAt,item,journal,firstPage,Callback.logAt,Callback.itemAt,Callback.index,
    entryAt,logged,Loaded.stamp,Loaded.pointer,denialTree,field,Service.Least.Initial.memo,
    Service.Least.Initial.token,Service.Least.Initial.newLog,Service.Least.Output.substRequest,
    Service.Least.two,nextCtx,nextCerts,goalAt,valueAt,receiverFrame,proofOfRoof,Item.bothAt,
    Item.packAt,pairTree,objectTree,atomic,orderAtom,roofItem,Depth.atom,Cert.Vault.pathArg,
    joinCode,ClosedUse.form,evidencePair,TreeScan.node,Cert.header,Exit.neg,TreeScan.push,Shelf.returnedTree,
    Shelf.target,Shelf.source,Shelf.liveOwner,Nested.Right.moved,ProofTree.Context.owner,ProofTree.Context.resume,
    val,selectedKey,note,noteAt,savedXs,savedTrees,address,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,
    indices,Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,
    plus,Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,size,
    hd,tl,lhs,rhs,header,Generate.decode,debit,chargedBody,Target.body,Target.pair,parts,companions,
    charge,Command.pointer,controls,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,enlarged,Permanent.glue,
    Permanent.arrows,Permanent.tag,Target.savedPage,width,Grid.indices,Opening.Birth.roof,Annotation.encode,
    reference,Links.ref,record,packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,OrdinaryCall.append,
    Links.target,Links.record,Links.number,sourceF,Links.fixedPart,Links.site,Annotation.origin,
    Annotation.pivot,counter,Annotation.left,Annotation.frame,Ledger.entry,Annotation.page,
    Links.context,Annotation.deps,Links.notes,Links.children,Travel.snoc,Travel.size,tagTerm,
    pair,fst,snd,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst,Fin.cases_zero]
  all_goals rfl

open LocalPair in
theorem graphSubst (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    (compute .graph k fuel pol (.var 0) (.var 1)).subst (Path.binaryArgs a t) =
      compute .graph k fuel pol a t := by
  have oneArg : (Fin.cases (motive := fun _ : Fin 2 => Term n) a (fun i => Fin.cases t Fin.elim0 i) 1) = t := rfl
  simp only [oneArg,compute,successor,Output.encode,Left.Register.pack,clock,papers,localData,clauses,
    packedSub,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.reg,Ordinary.bump,padLabels,Path.binaryArgs,LocalPair.valuesAt,
    tagged,pt,boundItem,Callback.source,counterBody,Aux.Boundary.rawQ,LocalPair.goal,
    question,frameAt,certsAt,item,journal,firstPage,Callback.logAt,Callback.itemAt,Callback.index,
    entryAt,logged,Loaded.stamp,Loaded.pointer,denialTree,field,Service.Least.Initial.memo,
    Service.Least.Initial.token,Service.Least.Initial.newLog,Service.Least.Output.substRequest,
    Service.Least.two,nextCtx,nextCerts,goalAt,valueAt,receiverFrame,proofOfRoof,Item.bothAt,
    Item.packAt,pairTree,objectTree,atomic,orderAtom,roofItem,Depth.atom,Cert.Vault.pathArg,
    joinCode,ClosedUse.form,evidencePair,TreeScan.node,Cert.header,Exit.neg,TreeScan.push,Shelf.returnedTree,
    Shelf.target,Shelf.source,Shelf.liveOwner,Nested.Right.moved,ProofTree.Context.owner,ProofTree.Context.resume,
    val,selectedKey,note,noteAt,savedXs,savedTrees,address,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,
    indices,Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,
    plus,Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,size,
    hd,tl,lhs,rhs,header,Generate.decode,debit,chargedBody,Target.body,Target.pair,parts,companions,
    charge,Command.pointer,controls,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,enlarged,Permanent.glue,
    Permanent.arrows,Permanent.tag,Target.savedPage,width,Grid.indices,Opening.Birth.roof,Annotation.encode,
    reference,Links.ref,record,packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,OrdinaryCall.append,
    Links.target,Links.record,Links.number,sourceF,Links.fixedPart,Links.site,Annotation.origin,
    Annotation.pivot,counter,Annotation.left,Annotation.frame,Ledger.entry,Annotation.page,
    Links.context,Annotation.deps,Links.notes,Links.children,Travel.snoc,Travel.size,tagTerm,
    pair,fst,snd,Term.subst_one,Term.subst_zero,Term.numeral,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst,Fin.cases_zero]
  all_goals rfl

open CounterReturn in
theorem counterSubst (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    (compute .counter k fuel pol (.var 0) (.var 1)).subst (Path.binaryArgs a t) =
      compute .counter k fuel pol a t := by
  have oneArg : (Fin.cases (motive := fun _ : Fin 2 => Term n) a (fun i => Fin.cases t Fin.elim0 i) 1) = t := rfl
  simp only [oneArg,compute,successor,Output.encode,Left.Register.pack,clock,papers,localData,clauses,
    packedSub,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.reg,Ordinary.bump,padLabels,Path.binaryArgs,CounterReturn.valuesAt,
    Travel.snoc,Travel.denial,Env.frozen,Travel.mapped,Support.Check.rep,Service.Least.Output.substRequest,CounterReturn.certsAt,Service.Least.two,CounterReturn.positive,
    CounterReturn.refutation,CounterReturn.copyAt,CounterReturn.recipient,CounterReturn.params,CounterReturn.negative,pointX,pointY,failCert,certGraph,witnessGraph,
    CounterReturn.graphItem,CounterReturn.memberItem,CounterReturn.graphFrame,Answer.member,Seal.Back.roofFormula,Depth.atom,TreeScan.node,
    Cert.header,evidencePair,atomic,Item.bothAt,Item.packAt,pairTree,objectTree,ClosedUse.form,
    valueAt,pt,CounterReturn.rep,CounterReturn.prior,CounterReturn.tick,Command.atDot,Return.tick,CounterReturn.travelData,CounterReturn.keyRecord,Return.marker,
    debit,parts,companions,charge,Command.pointer,controls,chargedBody,Target.body,Target.pair,
    width,Merge.image,Permanent.record,targetJoin,joinCode,Shelf.returnedTree,Shelf.target,
    Shelf.source,Shelf.liveOwner,Nested.Right.moved,ProofTree.Context.owner,ProofTree.Context.resume,
    selectedKey,note,noteAt,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,Cert.pointer,
    Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,
    Grid.indices,Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,
    Travel.plus,Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,
    Travel.size,hd,tl,lhs,rhs,header,Generate.decode,Env.obj,Exit.branch,Exit.neg,TreeScan.push,
    sourceF,Links.fixedPart,Links.site,Annotation.origin,Annotation.counter,Annotation.frame,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,History.numberSubst,Term.numeral,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
  all_goals rfl

/-- Binary term evaluation admits the arithmetic row translation even
    with dynamic programs inside the term. No bound on their syntax
    enters the controller slot. -/
def evaluate (d₀ : Case) (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    ArithmeticRow Δ (.eq (.binary (machine d₀ k fuel pol) a t) (compute d₀ k fuel pol a t)) := by
  have e := ArithmeticRow.evalTerm (Δ := Δ) (Path.binaryArgs a t)
    (compute d₀ k fuel pol (.var 0) (.var 1))
  cases d₀ <;> simp only [roofSubst,collectionSubst,graphSubst,counterSubst] at e <;> exact e

end DynamicOutput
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
