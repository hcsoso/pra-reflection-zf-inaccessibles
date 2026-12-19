import TimeTravelZF.BoundaryTableNestedLinkedBookCollectAnswer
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

open ReturnCode (slots selectors packed unpackAt)
open Support.Check.Origin (colHole colMatrix)

def assembleAt (k : Nat) (g src₀ _first₀ second₀ v q log pc w c j _l : Term n) :=
  answerCode k (header g).budget v q log pc w j c (Generate.decode src₀) (Generate.decode second₀)

def directTemplate (k : Nat) : Term 12 :=
  assembleAt k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)

set_option pp.maxSteps 2400 in
set_option maxHeartbeats 3200000 in
set_option linter.unusedSimpArgs false in
theorem directInst (k : Nat) (g src₀ first₀ second₀ v q log pc w c j l : Term n) :
    (directTemplate k).subst (slots g src₀ first₀ second₀ v q log pc w c j l) = assembleAt k g src₀ first₀ second₀ v q log pc w c j l := by
  simp only [directTemplate,answerCode,Ordinary.bump,colHole,colMatrix,slots,header,Generate.decode,debit,chargedBody,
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

def direct (k : Nat) : Program 2 := .comp (Test.term (directTemplate k)) ReturnCode.selectors

def directEq (k : Nat) (g src₀ first₀ second₀ v q log pc w c j l last third x call label y : Term n) :
    Proof Δ (.eq (.binary (direct k) g (ReturnCode.packed last third second₀ first₀ x call label src₀ v q log pc w c j l y))
      (assembleAt k g src₀ first₀ second₀ v q log pc w c j l)) := by
  have e := Test.termEq (Δ := Δ) (slots g src₀ first₀ second₀ v q log pc w c j l) (directTemplate k)
  rw [directInst] at e
  exact (ReturnCode.unpackAt (directTemplate k) g src₀ first₀ second₀ v q log pc w c j l last third x call label y).eqTrans e


def transport (eq : Proof Δ (.eq q y))
    (old : Proof Δ (ReturnCode.answer k N table p b log labels w f y)) :
    Proof Δ (ReturnCode.answer k N table p b log labels w f q) := by
  have tail := mapOne .rightCode eq
  have payload := mapOne .rightCode tail
  have value := mapOne .leftCode payload
  have code := mapOne .rightCode payload
  have data := Proof.conjRight (Proof.conjRight old)
  have ok := Proof.conjLeft data
  exact .conjIntro ((mapOne .leftCode eq).eqTrans (.conjLeft old))
    (.conjIntro ((mapOne .leftCode tail).eqTrans (.conjLeft (.conjRight old)))
      (.conjIntro (.conjIntro
        (Parametric.changeCert code (Parametric.relabel (.refl _) (.refl _) value.symmEq (.conjLeft ok)))
        ((mapTwo (paramCourse Ledger.Physical.step) code (.refl _)).eqTrans (.conjRight ok)))
        ((mapTwo (paramCourse TreeCheck.step) code (.refl _)).eqTrans (.conjRight data))))

def delivered (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i table pc x log labels w ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let N := (header g).budget
  let z := ticket x ctx cs
  let v := Shelf.saved z
  ReturnCode.answer k N table dst.log dst.board (logAt k init rest decide a i pc x log w)
    (padLabels labels 7) (Nested.Right.moved k v w) (target x)
    (.binary (direct k) g (Block.exitCode k init rest decide g i))

def deliver {next : Term n}
    (pre : Proof Δ (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (en : Proof Δ (TreeScan.enabled Replace.rule scanner x ctx)) :
    Proof Δ (delivered k init rest decide a i table pc x log labels w ctx cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let z := ticket x ctx cs
  let reg := fun m => Batch.Mixed.reg k pol g (Ordinary.bump m i)
  have packet := Proof.conjLeft (Proof.conjRight (Proof.conjRight (run pre en)))
  have eq := (mapTwo (direct k) (Proof.refl g) packet).eqTrans
    (directEq k g (reg 0) (reg 1) (reg 2) (Shelf.saved z) (trip (header g).budget z)
      log pc w (matrixAt x) (firstArg x) .zero (reg 4) (reg 3) (CollectRequest.anchorAt g (pt w (firstArg x)))
      (Block.sendLink z) .zero (pair z shelf))
  exact transport eq (answer pre en)

def deliverLaw (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  Formula.imp (live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (TreeScan.enabled Replace.rule scanner x ctx)
      (delivered k init rest decide a i table pc x log labels w ctx cs))

def deliverProof (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (deliverLaw k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let P := live k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next
  let E := TreeScan.enabled Replace.rule scanner x ctx
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  exact .impIntro (.impIntro (deliver h (.logical (.premise .zero))))

def deliverInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (deliverLaw k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact deliverProof _ _ _ _ _ _ _ _ _ _ _ _ _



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
