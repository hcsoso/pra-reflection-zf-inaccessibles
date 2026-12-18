import TimeTravelZF.BoundaryTableNestedSourceLedger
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

open Support.Check.Origin (leftHole rightHole)
namespace ReturnCode

def assembleAt (k : Nat) (g src₀ first₀ second₀ v q log pc w c j l : Term n) :=
  let N := (header g).budget
  let src := Generate.decode src₀
  let first := Generate.decode first₀
  let second := Generate.decode second₀
  let z := width k src.board
  let h := size src.log
  let u := triggerFrame 3 w z c h
  let d := triggerFrame 4 w z c h
  let mid := nextLog k N log (leftHole c) first.log (debit first.board) pc u
  let y := commonFrame k v w z
  let value := evidencePair (valAt k N v pc u first) (valAt k N v pc d second)
  let cert₁ := retarget k N v q log (leftHole c) pc u y first
  let cert₂ := retarget k N v q mid (rightHole c) pc d y second
  let tree := TreeScan.node (Cert.header (inner c) value y .zero) cert₁ cert₂
  let parent := Nested.Right.moved k v w
  let arg := Merge.image k v z
  pair parent (pair (.unary TriggerKeys.insertKey (pair j (pair l c)))
    (pair (proofValue arg value) (proofCode parent arg j l c value tree)))

def directTemplate (k : Nat) : Term 12 :=
  assembleAt k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)

def build (k : Nat) (g src₀ first₀ second₀ p b log pc w c j l : Term n) :=
  let N := (header g).budget
  assembleAt k g src₀ first₀ second₀ (Batch.Mixed.callerPage k N p b)
    (Batch.Mixed.callerFields k N p b) log pc w c j l

def template (k : Nat) : Term 12 :=
  build k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)

def slots (g src₀ first₀ second₀ p b log pc w c j l : Term n) : Fin 12 → Term n :=
  (Fin.cases g (Fin.cases src₀ (Fin.cases first₀ (Fin.cases second₀ (Fin.cases p (Fin.cases b (Fin.cases log (Fin.cases pc (Fin.cases w (Fin.cases c (Fin.cases j (Fin.cases l Fin.elim0))))))))))))

set_option pp.maxSteps 2400 in
set_option maxHeartbeats 3200000 in
set_option linter.unusedSimpArgs false in
theorem inst (k : Nat) (g src₀ first₀ second₀ p b log pc w c j l : Term n) :
    (template k).subst (slots g src₀ first₀ second₀ p b log pc w c j l) = build k g src₀ first₀ second₀ p b log pc w c j l := by
  simp only [template,slots,header,Generate.decode,debit,chargedBody,
    Target.body,Target.pair,parts,companions,charge,Command.pointer,
    controls,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Permanent.tag,Target.savedPage,width,
    Grid.indices,Opening.Birth.roof,Annotation.encode,reference,Links.ref,record,
    packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,
    TreeScan.node,Cert.header,Exit.neg,TreeScan.push,append,Links.target,
    Links.record,Links.number,sourceF,Links.fixedPart,Links.site,Annotation.origin,
    Annotation.pivot,counter,Annotation.left,Annotation.frame,Ledger.entry,Annotation.page,
    Links.context,Annotation.deps,Links.notes,Links.children,Travel.snoc,Travel.size,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,
    Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Nested.Right.moved,
    Nested.Right.renew,Copy.payload,Mixed.frameFor,keyDot,markDot,Merge.cap,
    Return.credit,Merge.image,Merge.count,size,noteAt,refAt,
    images,Env.packed,Env.nums,evidencePair,lhs,hd,
    tl,Fin.cases_zero,build,assembleAt,Batch.Mixed.callerPage,Batch.Mixed.callerFields,ChoiceBatch.pasteData,
    Travel.fields,dot,triggerFrame,Env.saved,nextLog,leftHole,
    rightHole,Support.Check.Origin.insMatrix,specialNote,specialRef,commonFrame,Env.extended,
    valAt,retarget,certAt,Active.cert,Path.Retain.rebuild,Path.run,
    Path.runAt,Path.addr,Path.radius,Travel.plus,Path.limit,Path.pack,
    inner,targetJoin,joinCode,Edges.proofValue,proofCode,joinTree,
    Depth.atom,TriggerDraw.atom,Copy.packetNote,Copy.newKey,Reserve.remaining,Merge.translated]
  all_goals rfl

set_option pp.maxSteps 2400 in
set_option maxHeartbeats 3200000 in
set_option linter.unusedSimpArgs false in
theorem directInst (k : Nat) (g src₀ first₀ second₀ v q log pc w c j l : Term n) :
    (directTemplate k).subst (slots g src₀ first₀ second₀ v q log pc w c j l) = assembleAt k g src₀ first₀ second₀ v q log pc w c j l := by
  simp only [directTemplate,slots,header,Generate.decode,debit,chargedBody,
    Target.body,Target.pair,parts,companions,charge,Command.pointer,
    controls,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Permanent.tag,Target.savedPage,width,
    Grid.indices,Opening.Birth.roof,Annotation.encode,reference,Links.ref,record,
    packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,
    TreeScan.node,Cert.header,Exit.neg,TreeScan.push,append,Links.target,
    Links.record,Links.number,sourceF,Links.fixedPart,Links.site,Annotation.origin,
    Annotation.pivot,counter,Annotation.left,Annotation.frame,Ledger.entry,Annotation.page,
    Links.context,Annotation.deps,Links.notes,Links.children,Travel.snoc,Travel.size,
    tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,
    Term.numeral,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Nested.Right.moved,
    Nested.Right.renew,Copy.payload,Mixed.frameFor,keyDot,markDot,Merge.cap,
    Return.credit,Merge.image,Merge.count,size,noteAt,refAt,
    images,Env.packed,Env.nums,evidencePair,lhs,hd,
    tl,Fin.cases_zero,assembleAt,Batch.Mixed.callerPage,Batch.Mixed.callerFields,ChoiceBatch.pasteData,
    Travel.fields,dot,triggerFrame,Env.saved,nextLog,leftHole,
    rightHole,Support.Check.Origin.insMatrix,specialNote,specialRef,commonFrame,Env.extended,
    valAt,retarget,certAt,Active.cert,Path.Retain.rebuild,Path.run,
    Path.runAt,Path.addr,Path.radius,Travel.plus,Path.limit,Path.pack,
    inner,targetJoin,joinCode,Edges.proofValue,proofCode,joinTree,
    Depth.atom,TriggerDraw.atom,Copy.packetNote,Copy.newKey,Reserve.remaining,Merge.translated]
  all_goals rfl

end ReturnCode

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
