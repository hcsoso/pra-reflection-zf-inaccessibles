import TimeTravelZF.CertificateSessionCollectionPayment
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
set_option pp.maxSteps 10000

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
open Path.Retain


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic (rows subRows subL subR rowSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Inaccessible.Induction.Provenance.Frozen (rowArgs)
open Arithmetic.Certificate.FamilyCode renaming left → takeL, right → takeR

namespace CollectionOrigin
open Ledger.Facts (pt)
open ProofTree.Context (branchEnv)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (unpackEdge)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic


open Arithmetic.Certificate.Parameter
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt, subHolds → geoSub
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedPair renaming result → pairData
open Support.Check (which)

def facts (k : Nat) (g v s t x : Term n) :=
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  let y := receiverFrame t x
  Formula.conj (pairEvidence k N src dst) (.conj (Env.live (width k (debit src.board)) (Env.obj y))
    (domain k (firstPage k N src) y))

def derive (row : Proof Δ (boundary k t r))
    (edge : Proof Δ (boundedEdge (snapshot k (Generate.decode v).log (Generate.decode v).board)
      (lhs x) (index t)))
    (step : Proof Δ (pairData k g v s .zero))
    (geo : Proof Δ (geometryAt k s))
    (pin : Proof Δ (.eq (Command.pointer (Generate.decode v).board) .zero))
    (live : Proof Δ (Env.live (width k (Generate.decode v).board) (Env.obj (ProofTree.Context.resume t))))
    (fuel : Proof Δ (Internal.lower (Frame.fuel (Generate.decode v).board) (.numeral 4))) :
    Proof Δ (facts k g v s t x) := by
  let src := Generate.decode v
  let N := (header g).budget
  let b := debit src.board
  have link := ChoiceBatch.register k N src.log b .zero 0 (.conjLeft step) (.conjLeft (.conjRight step))
  have next := Series.next (Δ := Δ) k N src.log b .zero 0
  have saved := batchControl (Δ := Δ) k N src.log b .zero 1
  have ctl := saved.eqTrans (controlEq (.refl (debit src.board)))
  have pair : Proof Δ (pairEvidence k N src (Generate.decode s)) :=
    .conjIntro link (.conjIntro next (.conjIntro next
      (.conjIntro (Target.appendSize _ _) (.conjIntro ((rightField ctl).eqTrans pin)
        (.conjLeft (.conjRight geo))))))
  have room := Proof.conjLeft (unpackEdge edge)
  have shape := branchEnv (Δ := Δ) (counter t) (Annotation.frame t)
  have bound₀ := Proof.conjRight (liveSlot shape row)
  have len := replaceBound (mapOne Lists.size (Proof.conjLeft shape)).symmEq (.refl _) (hasFirst row)
  exact .conjIntro pair (.conjIntro
    (replaceBound (Frame.debitWidth k src.board).symmEq (.refl _) (pushLive _ _ live room))
    (domainAtDraw N (src := src) fuel len
      (replaceBound (.refl _) (mapOne .succ bound₀.symmEq) (slot row))
      (Answer.retarget bound₀.symmEq edge)))

def law (k : Nat) (σ : Fin 6 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let t := σ 3
  let x := σ 4
  let src := Generate.decode v
  Formula.imp (boundary k t (σ 5))
    (.imp (boundedEdge (snapshot k src.log src.board) (lhs x) (index t))
    (.imp (pairData k g v s .zero)
    (.imp (geometryAt k s)
    (.imp (.eq (Command.pointer src.board) .zero)
    (.imp (Env.live (width k src.board) (Env.obj (ProofTree.Context.resume t)))
    (.imp (Internal.lower (Frame.fuel src.board) (.numeral 4))
      (facts k g v s t x)))))))

def proof (k : Nat) : Proof [] (law k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))))
  exact derive (k := k) (g := .var 0) (v := .var 1) (s := .var 2)
    (t := .var 3) (x := .var 4) (r := .var 5)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def rawFacts (k : Nat) (N p b q c u y : Term n) :=
  Formula.conj (pairAtLevel k N q c (width k b) (width k u) u .zero (size p) (size (savedPage p b)))
    (.conj (Env.live (width k b) (Env.obj y)) (domain k u y))

set_option linter.unusedSimpArgs false in
theorem rawSub {m : Nat} (σ : Fin n → Term m) (k : Nat) (N p b q c u y : Term n) :
    (rawFacts k N p b q c u y).subst σ =
      rawFacts k (N.subst σ) (p.subst σ) (b.subst σ) (q.subst σ) (c.subst σ) (u.subst σ) (y.subst σ) := by
  (subst_formulas rawFacts pairAtLevel Env.live domain)
  all_goals simp only [width,Target.savedPage,Source.cell,Travel.size,Target.pair,Travel.pair,fst,snd,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_unary]
  all_goals rfl

theorem factsSub {m : Nat} (σ : Fin n → Term m) (k : Nat) (g v s t x : Term n) :
    (facts k g v s t x).subst σ =
      facts k (g.subst σ) (v.subst σ) (s.subst σ) (t.subst σ) (x.subst σ) := by
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  have e := rawSub σ k N src.log (debit src.board) dst.log dst.board (firstPage k N src) (receiverFrame t x)
  simp only [src,dst,N,firstPage,History.seriesSubst,Generate.decode,History.header,fst,snd,
    debit,chargedBody,Target.body,Target.pair,parts,companions,charge,Command.pointer,controls,
    receiverFrame,ProofTree.Context.resume,Exit.branch,Annotation.frame,Annotation.counter,
    Env.extended,Travel.pair,lhs,tl,
    Term.subst_zero,Term.subst_binary,Term.subst_unary] at e
  exact e

set_option linter.unusedSimpArgs false in
theorem lawSub (k : Nat) (σ : Fin 6 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,factsSub,geoSub,Term.subst]
  (subst_formulas boundary boundedEdge snapshot index Env.live Internal.lower)
  all_goals simp only [pairData,Formula.subst,History.seriesSubst]
  all_goals (subst_formulas SourceBudget.spent)
  all_goals simp only [Frame.fuel,History.seriesSubst,Generate.decode,History.header,fst,snd,size,Term.subst_binary,Term.subst_unary,
    Term.subst,Term.subst_one,Term.subst_zero,Term.subst_ternary,Term.numeral,padLabels,Travel.snoc,
    debit,chargedBody,Target.body,Target.pair,parts,companions,charge,Command.pointer,controls,
    Series.tapeAt,Series.batchAt,Series.flag,roofLabel,Target.board,Permanent.tag,afterBirth,enlarged,Permanent.glue,Permanent.arrows,Target.savedPage,
    width,Service.Least.two,nextCtx,nextVals,nextCerts,goalAt,receiverFrame,ProofTree.Context.resume,
    Exit.branch,Annotation.frame,Annotation.counter,Env.extended,Env.obj,Env.nums,Env.packed,
    proofOfRoof,Item.bothAt,Item.packAt,pairTree,objectTree,atomic,orderAtom,roofItem,Depth.atom,
    Cert.Vault.pathArg,joinCode,ClosedUse.form,evidencePair,TreeScan.node,Cert.header,Exit.neg,
    TreeScan.push,Travel.pair,lhs,rhs,hd,tl,tagTerm,addMove,Action.tag,Permanent.roof,Source.cell,firstTape]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 6 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end CollectionOrigin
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
