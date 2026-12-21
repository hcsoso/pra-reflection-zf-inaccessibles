import TimeTravelZF.CertificateSessionSavedData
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


namespace SetNegative
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


def travelled (k : Nat) (g v s t r o : Term n) :=
  let pair := fun w y =>
    let ref := History.Insertion.roofs k (header g) (Generate.decode w)
    Formula.conj (.eq (Generate.decode y).log ref.log) (.eq (Generate.decode y).board ref.board)
  Formula.conj (matchesRow (Generate.decode s)
    (History.Insertion.issue k (header g) (Generate.decode v) o))
    (.conj (pair s t) (pair t r))

def negative (k : Nat) (g r table log w ctx xs cs f : Term n) :=
  let dst := Generate.decode r
  let d := Exit.neg f
  Shelf.entry k (header g).budget table dst.log dst.board log (Travel.size log)
    w d (Inputs.pick ctx xs d) (Inputs.pick ctx cs d)

def move (steps : Proof Δ (travelled k g v s t r o))
    (rows : Proof Δ (Shelf.valid k (header g).budget table (Generate.decode v).log
      (Generate.decode v).board log (Travel.size log) w ctx xs cs))
    (hit : Proof Δ (Travel.mem ctx (Exit.neg f))) :
    Proof Δ (negative k g r table log w ctx xs cs f) := by
  have old := Shelf.select rows hit
  have start := Nested.Right.onInsert (cfg := header g) (a := o)
    (src₀ := Generate.decode v) (dst₀ := Generate.decode s) (Proof.conjLeft steps) (Proof.conjLeft old)
  have first := Proof.conjLeft (Proof.conjRight steps)
  have second := Proof.conjRight (Proof.conjRight steps)
  have mid := Nested.change (Proof.conjLeft first) (Proof.conjRight first)
    (Nested.Right.repeatDraw .zero 2 (Nested.pay start))
  exact .conjIntro (Nested.change (Proof.conjLeft second) (Proof.conjRight second)
    (Nested.Right.repeatDraw .zero 2 (Nested.pay mid))) (Proof.conjRight old)

def law (k : Nat) (σ : Fin 13 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let t := σ 3
  let r := σ 4
  let o := σ 5
  let table := σ 6
  let log := σ 7
  let w := σ 8
  let ctx := σ 9
  let xs := σ 10
  let cs := σ 11
  let f := σ 12
  Formula.imp (travelled k g v s t r o)
    (.imp (Shelf.valid k (header g).budget table (Generate.decode v).log
      (Generate.decode v).board log (Travel.size log) w ctx xs cs)
    (.imp (Travel.mem ctx (Exit.neg f)) (negative k g r table log w ctx xs cs f)))

def proof (k : Nat) (σ : Fin 13 → Term n) : Proof [] (law k σ) :=
  .impIntro (.impIntro (.impIntro (move (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 13 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,travelled,negative,Formula.subst,Term.subst]
  (subst_formulas matchesRow Shelf.valid Travel.mem Shelf.entry Nested.archived Nested.tree Parametric.valid equalEnv)
  all_goals simp only [Nested.world,snapshot,Env.obj,Env.nums,owner,Env.get,Exit.pos,Exit.branch,Inputs.pick,Exit.neg,TreeScan.push,Cert.details,hd,tl,tagTerm,Formula.subst,History.Insertion.roofs,History.pairRow,History.seriesSubst,Series.tapeAt,Series.batchAt,Target.board,Permanent.tag,
    firstTape,Travel.fields,Merge.cap,Merge.output,Merge.image,remaining,Merge.translated,Merge.count,Travel.size,
    Frame.fuel,History.Insertion.issue,History.Insertion.row,
    History.Insertion.log,History.Insertion.board,History.Insertion.firstLog,History.Insertion.secondLog,History.Insertion.firstRoof,
    History.Insertion.base,History.Insertion.batch,Permanent.roof,Permanent.insert,Permanent.level,Target.savedPage,
    afterBirth,enlarged,Permanent.glue,Permanent.arrows,insertLabel,roofLabel,Term.subst_one,History.header,Generate.decode,debit,
    Command.charge,Command.pointer,parts,companions,controls,chargedBody,Target.body,Target.pair,addMove,Source.cell,
    Action.tag,Travel.pair,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero,
    Term.subst,Fin.cases_zero,numberSubst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 13 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end SetNegative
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