import TimeTravelZF.CertificateSessionRegularWriteGate
import TimeTravelZF.CertificateSessionCutGuardLaw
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

namespace RegularWrite
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open CutFiles (files padSub)
open Collect.Shared.Reentry.SetWrite renaming conditions → gateConditions
def output (k : Nat) (g v s labels tape table log shelf a y d m cs : Term n) :=
  let N := (header g).budget
  let src := Generate.decode v
  let dst := Generate.decode s
  let w := Seal.Regular.frame a y
  let xs := Seal.Regular.stash d m
  let ctx := Seal.Regular.depsCtx (n := n)
  let t := Cutting.memo k N .zero .zero w xs src
  let r := reference log Seal.Regular.question ctx .zero .zero
  let next := Cutting.extended k N .zero Seal.Regular.question .zero log w xs ctx src
  let stack := Travel.snoc shelf cs
  let L := padLabels labels 2
  let H := padLabels tape 2
  Formula.conj (gateConditions k t r)
    (.conj (dataAt k g s table L next stack)
    (.conj (Deep.Saved.valid next stack)
    (.conj (Vault.Scan.holds k L H dst.log next stack)
    (.conj (Credit.funded next)
    (.conj (PairFilter.retained k N dst.log dst.board L next)
      (fundedPages k L H N dst.log table next))))))

def inputsAt (k : Nat) (g v labels tape table log shelf a y d m cs : Term n) :=
  files k g v labels tape table log shelf (Seal.Regular.frame a y)
    Seal.Regular.depsCtx (Seal.Regular.stash d m) cs

def extend (state : Proof Δ (secure k g v))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (pages : let r := Generate.decode v
             Proof Δ (.eq (Generate.decode s).log (Series.logAt k (header g).budget r.log (debit r.board) .zero 2)))
    (budget : Proof Δ (Internal.lower (header g).budget (.numeral 2)))
    (cand : Proof Δ (Regularity.candidate k (header g).budget (Generate.decode v).board y))
    (old : Proof Δ (inputsAt k g v labels tape table log shelf a y d m cs))
    (dest : Proof Δ (inputsAt k g s (padLabels labels 2) (padLabels tape 2) table log shelf a y d m cs))
    (saved : Proof Δ (Deep.Saved.valid log shelf))
    (funded : Proof Δ (Credit.funded log)) :
    Proof Δ (output k g v s labels tape table log shelf a y d m cs) := by
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  let pc := Term.zero (n := n)
  let l := pc
  let f := Seal.Regular.question (n := n)
  let w := Seal.Regular.frame a y
  let xs := Seal.Regular.stash d m
  let ctx := Seal.Regular.depsCtx (n := n)
  let t := Cutting.memo k N pc l w xs src
  let r := reference log f ctx .zero .zero
  have pack := Proof.conjRight (Proof.conjRight (Proof.conjRight old))
  have rows := Proof.conjRight pack
  have len := Proof.conjLeft (Proof.conjLeft pack)
  have track : Proof Δ (Unary.tracking k N table src.log src.board log (size log)
      labels w ctx xs cs) :=
    .conjIntro (.conjRight state) (.conjIntro pos
      (.conjIntro len (.conjIntro (.conjLeft rows) (.conjLeft (.conjRight rows)))))
  let b := debit src.board
  have paid := Unary.charge track
  have first := Refill.draw (Series.flag 0) .zero .one (.binary (Machine.upperEdges k) b .zero)
    paid (Refill.charge track (.conjRight (.conjRight (.conjRight rows))))
  have mid := Unary.roofs 1 paid
  have data := Proof.conjRight (Proof.conjRight (Proof.conjRight mid))
  have second := Proof.conjRight (Proof.conjRight (Proof.conjRight dest))
  have scan := Proof.conjLeft (Proof.conjRight (Proof.conjRight dest))
  have sizeEq := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft dest))
  have archive := Refill.archive (src := src) (dst := dst) (w := w) (ctx := ctx) (xs := xs)
    (cs := cs) pc f l pages sizeEq scan
    (Vault.extendPage (P := dst.log) (Ticket.extendOne _ _) (Ticket.extendOne _ _)
      (Vault.longer _ _) (Unary.synced mid) (.conjLeft data) (.conjRight data) first)
  have res := Refill.pairReserve (Links.target t r) pages (.conjRight state) pos len
    (Proof.conjLeft (Proof.conjRight (Proof.conjLeft pack)))
  have funds := Proof.conjLeft second
  have out := data
  have h := mid
  have data := Proof.conjLeft dest
  have book := Cutting.save (src := src) (dst := dst) (w := w) (xs := xs) (ctx := ctx) (cs := cs)
    pc f l pages (.conjLeft data) (.conjLeft (.conjRight data))
    (.conjIntro (Fresh.moveRows pages (.refl _) (Shelf.page _ (.conjLeft out)))
      (Book.preserve (by
        simp only [padLabels,Travel.snoc,TreeScan.push,rise,Term.rename_binary,Term.rename_zero]
        exact fun hit => padKeep 1 hit) (Unary.synced h) (.conjLeft out) (.conjRight out)))
  have deep := ArithmeticReturn.cut k N pc f l w src
    (log := log) (shelf := shelf) (ctx := ctx) (xs := xs) (cs := cs)
    (.conjIntro saved (.conjLeft (.conjRight (.conjRight rows))))
  have ok := Service.Regular.Refill.admit (src := src) log a d m cand
  have tag := Proof.conjLeft (Proof.conjRight ok)
  have mode := Service.regularMode (Proof.conjRight (Proof.conjRight ok))
  have audit := Proof.conjRight (Proof.conjRight (Proof.conjLeft dest))
  have filter := Proof.conjLeft (Proof.conjRight dest)
  exact .conjIntro (record budget ok)
    (.conjIntro (.conjIntro (.conjLeft book) (.conjIntro (.conjRight book) (page (r := r) mode audit)))
    (.conjIntro (.conjLeft deep) (.conjIntro archive (.conjIntro (Refill.fund funded ok)
    (.conjIntro (SetLog.skip filter (Service.Regular.Refill.notSet (r := r) tag))
      (.conjIntro (.conjLeft funds) (.conjIntro res (.conjRight (.conjRight funds)))))))))

end RegularWrite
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
