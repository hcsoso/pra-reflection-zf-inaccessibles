import TimeTravelZF.CertificateSessionSetSite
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


namespace SetBook
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt


open SetPages (stages)

def double (eq : Proof Δ (.eq (Generate.decode s).log
    (History.Insertion.roofs k (header g) (Generate.decode v)).log)) :
    Proof Δ (.eq (size (Generate.decode s).log) (Ordinary.bump 2 (size (Generate.decode v).log))) := by
  let N := (header g).budget
  let src := Generate.decode v
  let b := debit src.board
  have e := Target.appendSize (Δ := Δ) src.log b
  have f := (Target.appendSize (Series.logAt k N src.log b .zero 1)
    (Series.body k N src.log b .zero 1)).eqTrans (mapOne .succ e)
  exact (mapOne Lists.size eq).eqTrans f

def advance (steps : Proof Δ (SetPages.stages k g v s t r q x)) :
    Proof Δ (.eq (size (Generate.decode q).log) (Ordinary.bump 7 (size (Generate.decode v).log))) := by
  have one := TableCopy.tripleClock (src₀ := Generate.decode v) (dst₀ := Generate.decode s)
    (cfg := header g) (k := k) (x := x) (Proof.conjLeft steps)
  have tail := Proof.conjRight steps
  have last := Proof.conjRight tail
  have two := (double (k := k) (g := g) (v := s) (s := t) (Proof.conjLeft tail)).eqTrans
    (mapOne .succ (mapOne .succ one))
  have three := (double (k := k) (g := g) (v := t) (s := r) (Proof.conjLeft last)).eqTrans
    (mapOne .succ (mapOne .succ two))
  exact (mapOne Lists.size (Proof.conjRight last)).eqTrans three

def grow (steps : Proof Δ (SetPages.stages k g v s t r q x))
    (ext : Ledger.Extends (rise labels) (rise L))
    (sync : Proof Δ (.eq (size labels) (size (Generate.decode v).log)))
    (state : Proof Δ (secure k g v))
    (store : Proof Δ (SetStore.kept k g v table log shelf))
    (book : Proof Δ (Book.holds k labels (Generate.decode v).log log shelf)) :
    Proof Δ (Book.holds k L (Generate.decode q).log log shelf) := by
  refine Book.grow ?_ ext sync (.conjRight (.conjRight state)) store book
  intro A idx item old
  have tail := Proof.conjRight steps
  have last := Proof.conjRight tail
  have start := Book.tripleSlot (src := Generate.decode v) (dst := Generate.decode s)
    (PRA.under A (Proof.conjLeft steps)) old
  have left := SetPages.pairPages (v := s) (s := t) (g := g) (k := k) (PRA.under A (Proof.conjLeft tail)) start
  have right := SetPages.pairPages (v := t) (s := r) (g := g) (k := k) (PRA.under A (Proof.conjLeft last)) left
  exact (mapTwo Lists.lookup (PRA.under A (Proof.conjRight last)) (.refl idx)).eqTrans right

def after (k : Nat) (q log shelf labels : Term n) :=
  Formula.conj (.eq (size labels) (size (Generate.decode q).log))
    (Book.holds k labels (Generate.decode q).log log shelf)

def pad (j : Nat) (sync : Proof Δ (.eq (size labels) h)) :
    Proof Δ (.eq (size (padLabels labels j)) (Ordinary.bump j h)) := by
  induction j with
  | zero => exact sync
  | succ j ih => exact (Travel.Birth.length _ _).eqTrans (mapOne .succ ih)

def both (w c : Term n)
    (steps : Proof Δ (SetPages.stages k g v s t r q x))
    (sync : Proof Δ (.eq (size labels) (size (Generate.decode v).log)))
    (state : Proof Δ (secure k g v))
    (store : Proof Δ (SetStore.kept k g v table log shelf))
    (book : Proof Δ (Book.holds k labels (Generate.decode v).log log shelf)) :
    Proof Δ (.conj (after k q log shelf (labelsAfter labels w c))
      (after k q log shelf (padLabels labels 7))) := by
  have len := (advance steps).symmEq
  have e := (Travel.Birth.length labels (Support.Check.Origin.label c (Env.obj w))).eqTrans
    (mapOne .succ sync)
  exact .conjIntro (.conjIntro ((pad 6 e).eqTrans len)
    (grow steps (Book.labelsExtend _ _ _) sync state store book))
    (.conjIntro ((Labels.padded 7 sync).eqTrans len)
      (grow steps (Collection.extendsSeven _) sync state store book))

end SetBook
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