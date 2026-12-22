import TimeTravelZF.CertificateSessionCallbackRecord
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

namespace CollectionPayment
open Ledger.Facts (pt)
open ProofTree.Context (branchEnv)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (unpackEdge)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic

def report (k : Nat) (_g s z : Term n) :=
  let dst := Generate.decode s
  Formula.imp (.eq (Service.mode (note z)) (.numeral 7))
    (.conj (.eq (Command.pointer dst.board) .zero)
      (.conj (Env.live (width k dst.board) (Env.obj (ProofTree.Context.resume (note z))))
        (Internal.lower (Frame.fuel dst.board) (.numeral 4))))

def read {src : Row n}
    (old : Proof Δ (Shelf.valid k (header g).budget table src.log src.board log
      (size log) w args vals certs))
    (audit : Proof Δ (PageTest.holds (Collect.program k) (header g).budget src.log log))
    (deny : Proof Δ (mem args (Exit.neg f)))
    (step : Proof Δ (Selected.physicalReturn k g (selectedKey args certs f) src (Generate.decode s)))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero)) :
    Proof Δ (report k g s (selectedKey args certs f)) := by
  have saved := PageTest.selected (src := src) audit old deny
  refine .impIntro ?_
  let z := selectedKey args certs f
  let M := Formula.eq (Service.mode (note z)) (.numeral 7)
  have mode := branchAssumption (Δ := Δ) (.eq (Service.mode (note z)) (.numeral 7))
  have info := Proof.impElim (useSaved (PRA.under M saved)) (PRA.under M zero)
  have paid := Proof.impElim (Proof.conjLeft info) mode
  have previous := Proof.conjRight paid
  have raw := Proof.conjRight (Shelf.fromContext old deny)
  have pin := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight raw))))
  have free := Service.Regular.clear (PRA.under M pin) (.impIntro (.impElim (Anchor.distinct 7 1 (by decide))
    ((PRA.under _ mode.symmEq).eqTrans assumeEq)))
  have board := Proof.conjLeft (Proof.conjRight (Proof.conjRight step))
  have ctl := Merge.controlEq (board.eqTrans (Merge.outputEq _ _ _ _))
  have ptr := (PRA.under M (mapOne .rightCode ctl)).eqTrans free
  let q := Shelf.trip (header g).budget z
  have obj := Proof.conjLeft (branchEnv (Δ := Δ) (counter (note z)) (Annotation.frame (note z)))
  have more := Merge.leftBound src.board q previous
  have live := replaceBound (PRA.under M ((postWidth k _ _ _).eqTrans (mapOne (Machine.width k) board).symmEq))
    (PRA.under M (mapOne .succ (Env.peakMap obj).symmEq)) more
  exact .conjIntro ptr (.conjIntro live (CallbackLevel.funds (PRA.under M step) (.conjLeft paid)))

def law (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let old := itemRows k g v table t (fst (snd (localData t))) args (snd (fst (clauses t))) certs
  Formula.imp (takeR old) (.imp (PageTest.holds (Collect.program k) (header g).budget (Generate.decode v).log (fst (papers t))) (.imp (Travel.mem args (Exit.neg F))
    (.imp (.conj (secure k g s) (tripArrived k g v s t))
      (.imp (.eq (Annotation.left (note (keyAt t))) .zero) (report k g s (keyAt t))))))

def proof (k : Nat) : Proof [] (law k Term.var) := by
  let t : Term 5 := .var 4
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_))))
  exact read (k := k) (g := .var 0) (table := .var 3)
    (src := Generate.decode (.var 1)) (s := .var 2)
    (log := fst (papers t))
    (w := fst (snd (localData t))) (args := fst (fst (clauses t)))
    (vals := snd (fst (clauses t))) (certs := fst (snd (clauses t))) (f := fst (snd (snd (clauses t))))
    (.conjLeft (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

theorem lawSub (k : Nat) (σ : Fin 5 → Term n) :
    (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,subR,subItems,secureSub,
    numberSubst,Term.subst,Travel.mem,Exit.neg,TreeScan.push,Generate.decode,
    clauses,localData,fst,snd,Term.subst_binary,Term.subst_unary]
  have h := Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing.lawSub k σ
  simp only [Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing.law,Formula.subst] at h
  have e := (Formula.imp.inj (Formula.conj.inj (Formula.imp.inj h).2).2).2
  rw [e]
  (subst_formulas PageTest.holds report keyAt papers Annotation.left)
  all_goals simp only [Generate.decode,History.header,fst,snd,
    Term.subst_unary,Term.subst]
  all_goals rfl

end CollectionPayment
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