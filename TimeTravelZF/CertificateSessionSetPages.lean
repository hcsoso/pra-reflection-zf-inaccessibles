import TimeTravelZF.CertificateSessionResumeLink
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


namespace SetPages
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


def checkAt (k : Nat) (g v log : Term n) :=
  PageTest.holds (Collect.program k) (header g).budget (Generate.decode v).log log

def pairPages (eq : Proof Δ (.eq (Generate.decode s).log
    (History.Insertion.roofs k (header g) (Generate.decode v)).log))
    (old : Proof Δ (Travel.slot (Generate.decode v).log j u)) :
    Proof Δ (Travel.slot (Generate.decode s).log j u) := by
  let src := Generate.decode v
  let b := debit src.board
  let y := Series.body k (header g).budget src.log b .zero 1
  exact (mapTwo Lists.lookup eq (.refl j)).eqTrans
    (Travel.Birth.old (cell y .zero) (Travel.Birth.old (cell b .zero) old))

def stages (k : Nat) (g v s t r q x : Term n) :=
  Formula.conj (matchesRow (Generate.decode s)
    (History.Insertion.issue k (header g) (Generate.decode v) x))
    (.conj (.eq (Generate.decode t).log (History.Insertion.roofs k (header g) (Generate.decode s)).log)
    (.conj (.eq (Generate.decode r).log (History.Insertion.roofs k (header g) (Generate.decode t)).log)
      (.eq (Generate.decode q).log (Generate.decode r).log)))

def transport (steps : Proof Δ (stages k g v s t r q x))
    (store : Proof Δ (Store.holds k (header g).budget table (Generate.decode v).log log shelf))
    (audit : Proof Δ (checkAt k g v log)) : Proof Δ (checkAt k g q log) := by
  refine PageTest.grow ?_ store audit
  intro P idx item old
  have tail := Proof.conjRight steps
  have last := Proof.conjRight tail
  have start := Book.tripleSlot (src := Generate.decode v) (dst := Generate.decode s)
    (PRA.under P (Proof.conjLeft steps)) old
  have left := pairPages (v := s) (s := t) (g := g) (k := k) (PRA.under P (Proof.conjLeft tail)) start
  have right := pairPages (v := t) (s := r) (g := g) (k := k) (PRA.under P (Proof.conjLeft last)) left
  exact (mapTwo Lists.lookup (PRA.under P (Proof.conjRight last)) (.refl idx)).eqTrans right

def law (k : Nat) (σ : Fin 10 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let t := σ 3
  let r := σ 4
  let q := σ 5
  let x := σ 6
  let table := σ 7
  let log := σ 8
  let shelf := σ 9
  Formula.imp (stages k g v s t r q x)
    (.imp (Store.holds k (header g).budget table (Generate.decode v).log log shelf)
      (.imp (checkAt k g v log) (checkAt k g q log)))

def proof (k : Nat) (σ : Fin 10 → Term n) : Proof [] (law k σ) :=
  .impIntro (.impIntro (.impIntro (transport (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 10 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,stages,checkAt,Formula.subst,Term.subst]
  (subst_formulas matchesRow Store.holds PageTest.holds)
  all_goals simp only [History.Insertion.roofs,History.pairRow,History.seriesSubst,Series.tapeAt,Series.batchAt,Target.board,Permanent.tag,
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
    (σ : Fin 10 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _) bound

end SetPages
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