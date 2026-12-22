import TimeTravelZF.CertificateSessionCounterReturnWith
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
namespace Refill
open Service.Regular.Refill
open Seal.Regular (goal memberFormula memberTree depsCtx stash question)
open Seal.Regular.Gate (firstRep)
open Path.Retain
open Left.Register (clock papers localData clauses)
namespace DynamicRegular
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (packedSub)
open TimeTravelZF.Arithmetic.Certificate.Parameter

def nextRegister (k : Nat) (fuel : Program 1) (pol : Program 3) (a i log labels tape shelf args certs f origin : Term n) :=
  let g := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.packed fuel k a
  let N := (header g).budget
  let j := Term.unary .succ (.unary .succ i)
  let src := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now k pol g j
  let z := selectedKey args certs f
  let X := firstRep (Annotation.frame (note z))
  let y := Service.Regular.candidate k g args certs f
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees shelf z) .zero
  let m := Service.Regular.Refill.payload k g args certs f
  let w := Seal.Regular.frame X y
  let xs := stash d m
  let cs := pairTrees X y d c m
  let nextLog := Cutting.extended k N .zero question .zero log w xs depsCtx src
  let tree := Cutting.cert k N .zero question .zero log w xs depsCtx src
  let x := Cutting.value k N .zero .zero w xs src
  Left.Register.pack (.unary .succ j) nextLog (padLabels labels 2) (padLabels tape 2) w (snoc shelf cs)
    (TreeScan.push goal depsCtx) (TreeScan.push (argument y m x) xs)
    (TreeScan.push (Service.Regular.Refill.witness w y m x tree) cs) goal origin

def compute (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :=
  nextRegister k fuel pol a (clock t) (fst (papers t)) (snd (papers t)) (fst (localData t))
    (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

def machine (k : Nat) (fuel : Program 1) (pol : Program 3) : Program 2 :=
  Inputs.Test.term (compute k fuel pol (.var 0) (.var 1))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4800000 in
set_option pp.maxSteps 400 in
theorem computeSubst (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    (compute k fuel pol (.var 0) (.var 1)).subst (Path.binaryArgs a t) = compute k fuel pol a t := by
  have oneArg : (Fin.cases (motive := fun _ : Fin 2 => Term n) a (fun i => Fin.cases t Fin.elim0 i) 1) = t := rfl
  simp only [oneArg,compute,nextRegister,Left.Register.pack,clock,papers,localData,clauses,TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now,
    TimeTravelZF.Inaccessible.Induction.Provenance.Restart.reg,packedSub,padLabels,Service.Regular.Refill.witness,Service.Regular.Refill.argument,swappedTree,repack,pairTrees,Service.Regular.Refill.negative,Seal.Regular.memberTree,
    Seal.Regular.goal,Seal.Regular.target,Seal.Regular.overlap,Seal.Regular.question,Seal.Regular.depsCtx,
    Seal.Regular.frame,Seal.Regular.stash,Seal.Regular.Gate.firstRep,val,
    Cutting.extended,Cutting.memo,Cutting.value,Cutting.cert,Cutting.ptr,
    Depth.atom,joinCode,evidencePair,Service.Regular.candidate,Service.Regular.Refill.payload,selectedKey,note,noteAt,
    savedXs,savedTrees,address,refAt,images,Shelf.liveTree,ProofTree.Move.proofAt,
    Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Shelf.saved,Shelf.trip,ChoiceBatch.pasteData,
    Merge.dot,Travel.fields,levelAt,Shelf.first,Shelf.second,amountAt,historyA,historyB,markDot,indices,
    Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,plus,
    Nested.Right.run,Env.packed,Env.extended,Env.nums,Merge.translated,Merge.count,size,
    hd,tl,lhs,rhs,header,Generate.decode,debit,chargedBody,
    Target.body,Target.pair,parts,companions,Command.charge,Command.pointer,
    controls,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Permanent.tag,Target.savedPage,width,
    Grid.indices,Opening.Birth.roof,Annotation.encode,reference,Links.ref,record,
    packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,
    TreeScan.node,Cert.header,Exit.neg,TreeScan.push,OrdinaryCall.append,Links.target,
    Links.record,Links.number,sourceF,Links.fixedPart,Links.site,Annotation.origin,
    Annotation.pivot,counter,Annotation.left,Annotation.frame,Ledger.entry,Annotation.page,
    Links.context,Annotation.deps,Links.notes,Links.children,Travel.snoc,Travel.size,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,
    Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,History.numberSubst,Term.subst,Path.binaryArgs,Fin.cases_zero]
  all_goals rfl

def evaluate (k : Nat) (fuel : Program 1) (pol : Program 3) (a t : Term n) :
    ArithmeticRow Δ (.eq (.binary (machine k fuel pol) a t) (compute k fuel pol a t)) := by
  have e := ArithmeticRow.evalTerm (Δ := Δ) (Path.binaryArgs a t) (compute k fuel pol (.var 0) (.var 1))
  rw [computeSubst] at e
  exact e

def prepared (k : Nat) (fuel : Program 1) (pol : Program 3) (site init : Program 1) (rest fallback scanner : Program 3) (table : Term n) (a i log labels tape shelf args certs f origin : Term n) :=
  let g := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.packed fuel k a
  let N := (header g).budget
  let j := Term.unary .succ (.unary .succ i)
  let src := TimeTravelZF.Inaccessible.Induction.Provenance.Restart.now k pol g j
  let z := selectedKey args certs f
  let X := firstRep (Annotation.frame (note z))
  let y := Service.Regular.candidate k g args certs f
  let d := Env.get (savedXs z) .zero
  let c := Env.get (savedTrees shelf z) .zero
  let m := Service.Regular.Refill.payload k g args certs f
  let w := Seal.Regular.frame X y
  let xs := stash d m
  let cs := pairTrees X y d c m
  let nextLog := Cutting.extended k N .zero question .zero log w xs depsCtx src
  let tree := Cutting.cert k N .zero question .zero log w xs depsCtx src
  let x := Cutting.value k N .zero .zero w xs src
  TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.readyAt fuel site k init rest fallback scanner a (.unary .succ j) table nextLog (padLabels labels 2) (padLabels tape 2) w (snoc shelf cs)
    (TreeScan.push goal depsCtx) (TreeScan.push (argument y m x) xs)
    (TreeScan.push (Service.Regular.Refill.witness w y m x tree) cs) goal origin

def ready (k : Nat) (fuel : Program 1) (pol : Program 3) (site init : Program 1) (rest fallback scanner : Program 3) (table : Term n) (a t : Term n) :=
  prepared k fuel pol site init rest fallback scanner table a (clock t) (fst (papers t)) (snd (papers t)) (fst (localData t))
    (snd (snd (localData t))) (fst (fst (clauses t))) (fst (snd (clauses t)))
    (fst (snd (snd (clauses t)))) (snd (snd (snd (clauses t))))

end DynamicRegular
end Refill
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
