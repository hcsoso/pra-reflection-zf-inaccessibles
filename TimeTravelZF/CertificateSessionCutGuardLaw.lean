import TimeTravelZF.CertificateSessionCutGuard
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


namespace CutGuard
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)
def law (k : Nat) (σ : Fin 15 → Term n) :=
  let g := σ 0
  let v := σ 1
  let src := Generate.decode v
  let dst := Generate.decode (σ 2)
  let N := (header g).budget
  let b := debit src.board
  let items := fun r l t => files k g r l t (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10) (σ 11)
  Formula.imp (secure k g v) (.imp (Inputs.inRange src.log .zero)
    (.imp (.eq dst.log (Series.logAt k N src.log b .zero 2))
    (.imp (nonzeroTerm (σ 14))
    (.imp (items v (σ 3) (σ 4))
    (.imp (items (σ 2) (padLabels (σ 3) 2) (padLabels (σ 4) 2))
      (.imp (Deep.Saved.valid (σ 6) (σ 7))
    (.imp (Credit.funded (σ 6))
      (output k g v (σ 2) (σ 5) (σ 3) (σ 4) (σ 6) (σ 7) (σ 12) (σ 13) (σ 14)
        (σ 8) (σ 9) (σ 10) (σ 11)))))))))

def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (extend
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))))))

set_option linter.unusedSimpArgs false in
theorem certSub {m : Nat} (σ : Fin n → Term m) (N pc f l log w xs ctx v : Term n) :
    (Cutting.cert k N pc f l log w xs ctx (Generate.decode v)).subst σ =
      Cutting.cert k (N.subst σ) (pc.subst σ) (f.subst σ) (l.subst σ) (log.subst σ)
        (w.subst σ) (xs.subst σ) (ctx.subst σ) (Generate.decode (v.subst σ)) ∧
    (Cutting.value k N pc l w xs (Generate.decode v)).subst σ =
      Cutting.value k (N.subst σ) (pc.subst σ) (l.subst σ) (w.subst σ) (xs.subst σ)
        (Generate.decode (v.subst σ)) := by
  simp only [Cutting.cert,Cutting.value,Cutting.ptr,Cutting.memo,
    Cert.header,TreeScan.node,Exit.neg,record,packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,
    Generate.decode,debit,chargedBody,Target.body,Target.pair,parts,companions,Command.charge,Command.pointer,
    controls,Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,
    roofLabel,time,Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,Permanent.tag,Target.savedPage,width,
    Grid.indices,Opening.Birth.roof,Annotation.encode,reference,Links.ref,
    size,hd,tl,plus,TreeScan.push,tagTerm,Travel.pair,fst,snd,Term.subst_one,Term.subst_zero,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,History.numberSubst]
  all_goals constructor <;> first | trivial | rfl

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 15 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,output,files,Formula.subst,secureSub,History.seriesSubst,padSub,Term.subst]
  have pairEq := certSub (k := k) σ (header (.var 0)).budget (.var 12) (.var 13) (.var 14)
    (.var 6) (.var 8) (.var 10) (.var 9) (.var 1)
  (subst_formulas dataAt Store.holds Book.holds PageTest.holds PairFilter.retained SetLog.valid
    Vault.Scan.holds fundedPages ArithmeticSeed.rows Shelf.valid Tail.checks Deep.aligned Vault.checked
    Inputs.inRange Deep.Saved.valid Credit.funded ArithmeticReturn.checks)
  all_goals simp only [CutBook.extendedSub,pairEq.1,pairEq.2,Term.subst,TreeScan.push,Exit.neg,tagTerm,
    Term.subst_binary,History.numberSubst]
  all_goals simp only [padSub,Generate.decode,History.header,fst,snd,chargedBody,debit,
    nonzeroTerm,Formula.neg,Formula.subst,Travel.snoc,TreeScan.push,Target.body,
    Target.pair,parts,Command.charge,Command.pointer,companions,controls,Travel.pair,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 15 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _) bound



end CutGuard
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