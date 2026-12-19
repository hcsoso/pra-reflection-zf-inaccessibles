import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularTrack
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossRegularBank
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastPass
import TimeTravelZF.BoundaryTableNestedBankOnly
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
namespace RowBatch
open Unary (tracking)
open Path.Retain
open Service.Least.Drawing (moveTrack trackFree)
open Ledger.Seal


/-- Each numerical insertion adds its numbered label and an empty
continuation slot. Both tapes must match the intermediate archive. -/
def kept (k : Nat) (N table p b log labels tape w ctx xs cs : Term n) :=
  Formula.conj (tracking k N table p b log (size log) labels w ctx xs cs)
    (.conj (Refill.reserve k labels tape N p table log)
    (.conj (Left.ReserveCheck.Tape.valid tape)
    (.conj (Check.Cells.valid (Check.packetGuard k) tape)
      (Vault.checked k labels tape (snapshot k p b) w ctx xs cs))))

theorem keptFree (k : Nat) (N table p b log labels tape w ctx xs cs : Term n) :
    QuantifierFree (kept k N table p b log labels tape w ctx xs cs) :=
  .conj (trackFree _ _ _ _ _ _ _ _ _ _ _)
    (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
    (.conj (.eq _ _) (.conj (.eq _ _)
      (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
        (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
          (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))

theorem substKept {m : Nat} (σ : Fin n → Term m) (k : Nat)
    (N table p b log labels tape w ctx xs cs : Term n) :
    (kept k N table p b log labels tape w ctx xs cs).subst σ =
      kept k (N.subst σ) (table.subst σ) (p.subst σ) (b.subst σ) (log.subst σ)
        (labels.subst σ) (tape.subst σ) (w.subst σ) (ctx.subst σ) (xs.subst σ) (cs.subst σ) := by
  simp only [kept,tracking,Prefix.Check.stateSubst,Inputs.inRange,Internal.lower,
    Tail.checks,Ledger.Physical.aligned,TreeCheck.aligned,Refill.reserve,MobilePair.Bank.valid,
    Seal.Records.params,Seal.Match.valid,Left.ReserveCheck.Tape.valid,Check.Cells.valid,
    Entries.allAt,Vault.checked,Vault.aligned,Vault.params,Left.ReserveCheck.rows,Check.rows,
    Shelf.valid,Parametric.Checked.checks,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,
    Context.base,ProofTree.config,Nested.world,snapshot,archive,Prefix.Check.paged,Prefix.Check.body,
    Prefix.Check.entries,parts,controls,width,Travel.mapped,Grid.indices,size,pair,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def movePages (e : Proof Δ (.eq Z p))
    (old : Proof Δ (kept k N table p b log labels tape w ctx xs cs)) :
    Proof Δ (kept k N table Z b log labels tape w ctx xs cs) := by
  let A := kept k (rise N) (rise table) (.var 0) (rise b) (rise log) (rise labels) (rise tape) (rise w) (rise ctx) (rise xs) (rise cs)
  have inst (z : Term n) : A.instantiate z = kept k N table z b log labels tape w ctx xs cs := by
    simp only [A,Formula.instantiate,substKept,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e.symmEq
  rw [inst]
  exact old

def moveBoard (e : Proof Δ (.eq Z b))
    (old : Proof Δ (kept k N table p b log labels tape w ctx xs cs)) :
    Proof Δ (kept k N table p Z log labels tape w ctx xs cs) := by
  let A := kept k (rise N) (rise table) (rise p) (.var 0) (rise log) (rise labels) (rise tape) (rise w) (rise ctx) (rise xs) (rise cs)
  have inst (z : Term n) : A.instantiate z = kept k N table p z log labels tape w ctx xs cs := by
    simp only [A,Formula.instantiate,substKept,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e.symmEq
  rw [inst]
  exact old

def moveLabels (e : Proof Δ (.eq Z labels))
    (old : Proof Δ (kept k N table p b log labels tape w ctx xs cs)) :
    Proof Δ (kept k N table p b log Z tape w ctx xs cs) := by
  let A := kept k (rise N) (rise table) (rise p) (rise b) (rise log) (.var 0) (rise tape) (rise w) (rise ctx) (rise xs) (rise cs)
  have inst (z : Term n) : A.instantiate z = kept k N table p b log z tape w ctx xs cs := by
    simp only [A,Formula.instantiate,substKept,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e.symmEq
  rw [inst]
  exact old

def moveTape (e : Proof Δ (.eq Z tape))
    (old : Proof Δ (kept k N table p b log labels tape w ctx xs cs)) :
    Proof Δ (kept k N table p b log labels Z w ctx xs cs) := by
  let A := kept k (rise N) (rise table) (rise p) (rise b) (rise log) (rise labels) (.var 0) (rise w) (rise ctx) (rise xs) (rise cs)
  have inst (z : Term n) : A.instantiate z = kept k N table p b log labels z w ctx xs cs := by
    simp only [A,Formula.instantiate,substKept,dropRise,Term.subst,Fin.cases_zero]
  rw [← inst]
  apply Proof.replace A e.symmEq
  rw [inst]
  exact old

def change (ep : Proof Δ (.eq P p)) (eb : Proof Δ (.eq B b)) (el : Proof Δ (.eq L labels))
    (et : Proof Δ (.eq H tape)) (old : Proof Δ (kept k N table p b log labels tape w ctx xs cs)) :
    Proof Δ (kept k N table P B log L H w ctx xs cs) :=
  movePages ep (moveBoard eb (moveLabels el (moveTape et old)))

end RowBatch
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
