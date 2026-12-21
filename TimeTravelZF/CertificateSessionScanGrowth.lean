import TimeTravelZF.CertificateSessionVaultItems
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


namespace SetScan
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.PairStep renaming result → pairData
set_option maxHeartbeats 3000000

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.LinkCall renaming resultAt → callResult
variable {v₁ v₂ v₃ v₄ : Term n}
set_option maxHeartbeats 8000000

open Path.Retain
def grow (steps : Proof Δ (SetPages.stages k g v s t r q x))
    (ext : Ledger.Extends (rise labels) (rise L))
    (sync : Proof Δ (.eq (size labels) (size (Generate.decode v).log)))
    (state : Proof Δ (secure k g v))
    (store : Proof Δ (SetStore.kept k g v table log shelf))
    (book : Proof Δ (Book.holds k labels (Generate.decode v).log log shelf))
    (cells : Proof Δ (Vault.Scan.holds k labels tape (Generate.decode v).log log shelf)) :
    Proof Δ (Vault.Scan.holds k L (padLabels tape 7) (Generate.decode q).log log shelf) := by
  refine Vault.grow ?_ ext sync (.conjRight (.conjRight state)) store book (Collection.extendsSeven tape) (SetBirth.padLength tape 7) cells
  intro A idx item old
  have tail := Proof.conjRight steps
  have last := Proof.conjRight tail
  have start := Book.tripleSlot (src := Generate.decode v) (dst := Generate.decode s)
    (PRA.under A (Proof.conjLeft steps)) old
  have left := SetPages.pairPages (v := s) (s := t) (g := g) (k := k) (PRA.under A (Proof.conjLeft tail)) start
  have right := SetPages.pairPages (v := t) (s := r) (g := g) (k := k) (PRA.under A (Proof.conjLeft last)) left
  exact (mapTwo Lists.lookup (PRA.under A (Proof.conjRight last)) (.refl idx)).eqTrans right

def result (k : Nat) (g v s t q log shelf labels tape pc w x : Term n) :=
  let N := (header g).budget
  let src := Generate.decode v
  let mid := Generate.decode t
  let pages := (Generate.decode q).log
  let c := bodyArg x
  Formula.conj
    (Vault.Scan.holds k (labelsAfter labels w c) (padLabels tape 7) pages
      (InsertRows.finalLog k g s t log pc w c src) (Travel.snoc (Travel.snoc shelf .zero) .zero))
    (Vault.Scan.holds k (padLabels labels 7) (padLabels tape 7) pages
      (Collection.serviceLog k N log pc w x src mid) (Travel.snoc shelf .zero))

def both (pc w x : Term n)
    (steps : Proof Δ (SetPages.stages k g v s t r q o))
    (sync : Proof Δ (.eq (size labels) (size (Generate.decode v).log)))
    (state : Proof Δ (secure k g v))
    (store : Proof Δ (SetStore.kept k g v table log shelf))
    (book : Proof Δ (Book.holds k labels (Generate.decode v).log log shelf))
    (cells : Proof Δ (Vault.Scan.holds k labels tape (Generate.decode v).log log shelf)) :
    Proof Δ (result k g v s t q log shelf labels tape pc w x) := by
  let src := Generate.decode v
  let first := Generate.decode s
  let second := Generate.decode t
  let c := bodyArg x
  let N := (header g).budget
  let h := size src.log
  let a := width k src.board
  have ins := grow steps (Book.labelsExtend labels w c) sync state store book cells
  have col := grow steps (Collection.extendsSeven labels) sync state store book cells
  have left := SetBirth.addService N (leftHole c) first.log (debit first.board) pc (triggerFrame 3 w a c h)
    (.conjLeft store) ins
  have len := (Travel.Birth.length (Δ := Δ) shelf .zero).eqTrans (mapOne .succ (Proof.conjLeft store))
  refine .conjIntro (SetBirth.addService N (rightHole c) second.log (debit second.board) pc
    (triggerFrame 4 w a c h) (len.eqTrans (Travel.Birth.length _ _).symmEq) left) ?_
  exact SetBirth.addService N (Support.Check.Origin.colHole (firstArg x) (Collection.matrixAt x))
    second.log (debit second.board) pc (Collection.serviceFrame k src w x) (Proof.conjLeft store) col


end SetScan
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