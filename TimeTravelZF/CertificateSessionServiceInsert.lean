import TimeTravelZF.CertificateSessionSetPayment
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


namespace ServiceRows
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
open Collect.Shared.Reentry.SetWrite (conditions registerSet)
open Pages in
def keep (step : Proof Δ (pairData k g s t))
    (old : Proof Δ (memory k (Generate.decode s) past (header g).budget a v h)) :
    Proof Δ (memory k (Generate.decode t) past (header g).budget a v h) := by
  let src := Generate.decode s
  let N := (header g).budget
  have data := step
  have board := Proof.conjLeft (Proof.conjRight data)
  have archive := Proof.conjLeft old
  have hit := Travel.Birth.old (cell (Series.body k N src.log (debit src.board) .zero 1) .zero)
    (Travel.Birth.old (cell (debit src.board) .zero) (Proof.conjLeft archive))
  exact .conjIntro (Pages.remember archive ((mapTwo Lists.lookup (.conjLeft data) (.refl _)).eqTrans hit))
    (Pages.changeBoard board (trioSeries src.log 2 (.conjRight old)))

def initial (step : Proof Δ (matchesRow dst₀ (History.Insertion.issue k cfg src₀ x)))
    (old : Proof Δ (PairFilter.retained k cfg.budget src₀.log src₀.board labels log)) :
    Proof Δ (PairFilter.retained k cfg.budget dst₀.log dst₀.board labels log) := by
  let b := debit src₀.board
  let N := cfg.budget
  let p := src₀.log
  let a := Permanent.level k b x
  have before := PairFilter.changeLog b (.refl p) old
  have first := PairFilter.addPage (History.Insertion.base k N p b x) before
  have second := PairFilter.addPage (History.Insertion.firstRoof k N p b x a) first
  exact PairFilter.changeLog _ (.conjLeft step) (PairFilter.addPage dst₀.board second)

def pairStep (step : Proof Δ (pairData k g s t))
    (old : Proof Δ (PairFilter.retained k N (Generate.decode s).log (Generate.decode s).board labels log)) :
    let dst := Generate.decode t
    Proof Δ (PairFilter.retained k N dst.log dst.board labels log) := by
  let src := Generate.decode s
  let b := debit src.board
  let u := Series.body k (header g).budget src.log b .zero 1
  have eq := Proof.conjLeft step
  have first := PairFilter.addPage u (PairFilter.changeLog b (.refl src.log) old)
  exact PairFilter.changeLog _ eq (PairFilter.addPage u first)


def serviceAt (j : Nat) (k : Nat) (N log pc f w v c h : Term n) (dst : Row n) :=
  Collect.Shared.Reentry.SetWrite.conditions k (specialNote k N dst.log (debit dst.board) pc (triggerFrame j w v c h))
    (specialRef log f)

def inserted (k : Nat) (g v s t q log labels pc w c : Term n) :=
  let src := Generate.decode v
  let left := Generate.decode s
  let right := Generate.decode t
  let last := Generate.decode q
  let N := (header g).budget
  let a := width k src.board
  let h := size src.log
  let mid := nextLog k N log (leftHole c) left.log (debit left.board) pc (triggerFrame 3 w a c h)
  Formula.conj (serviceAt 3 k N log pc (leftHole c) w a c h left)
    (.conj (serviceAt 4 k N mid pc (rightHole c) w a c h right)
      (PairFilter.retained k N last.log last.board (labelsAfter labels w c)
        (InsertRows.finalLog k g s t log pc w c src)))

def insert (pc : Term n)
    (step : Proof Δ (matchesRow (Generate.decode s)
      (History.Insertion.issue k (header g) (Generate.decode v) x)))
    (left : Proof Δ (pairData k g s t))
    (right : Proof Δ (pairData k g t r))
    (back : Proof Δ (.eq (Generate.decode q).log (Generate.decode r).log))
    (fuel : Proof Δ (Ordinary.entry (Generate.decode v).board h))
    (scope : Proof Δ (Support.Check.Scope.oneArg (width k (Generate.decode v).board) (Env.obj w) c))
    (paid : Proof Δ (prices (header g).budget c))
    (sync : Proof Δ (.eq (size labels) (size (Generate.decode v).log)))
    (old : Proof Δ (PairFilter.retained k (header g).budget (Generate.decode v).log (Generate.decode v).board labels log)) :
    Proof Δ (inserted k g v s t q log labels pc w c) := by
  let src := Generate.decode v
  have grow : Proof Δ (PairFilter.retained k (header g).budget src.log src.board (labelsAfter labels w c) log) :=
    SetLog.advance (fun h => h)
      (fun hit => padKeep 6 (Travel.Birth.keep (Support.Check.Origin.label c (Env.obj w)) hit)) old
  have facts := checkTriggers w (width k src.board) sync (withinPrev (.conjLeft paid))
    (withinPrev (.conjLeft (.conjRight paid))) (.conjRight (.conjRight paid))
  have pos := Frame.debitWidth (Δ := Δ) k src.board
  have mem₁ := Pages.fromDraw step (Pages.priced fuel)
  have mem₂ := keep left mem₁
  have hit₁ := Support.Check.left (Pages.demand mem₁ w c 3 pos) (Support.Check.savedTag _ _ _ _ _)
  have hit₂ := Support.Check.right (Pages.demand mem₂ w c 4 pos) (Support.Check.savedTag _ _ _ _ _)
  have first := Collect.Shared.Reentry.SetWrite.registerSet (src₀ := Generate.decode s) (j := 3) (by decide) (by decide) pc (leftHole c)
    (SetBirth.mode 2 k _ _ _ _ _ _ _)
    (initial step grow) hit₁ (.conjLeft facts)
    (Support.Check.Scope.build w (size src.log) 3 (Support.Check.Scope.leftForm scope))
    (savedLive _ _ _ (nodeLive _ _))
  have second := Collect.Shared.Reentry.SetWrite.registerSet (src₀ := Generate.decode t) (j := 4) (by decide) (by decide) pc (rightHole c)
    (SetBirth.mode 3 k _ _ _ _ _ _ _)
    (pairStep left (.conjRight first)) hit₂ (.conjRight facts)
    (Support.Check.Scope.build w (size src.log) 4 (Support.Check.Scope.rightForm scope))
    (savedLive _ _ _ (nodeLive _ _))
  exact .conjIntro (.conjLeft first) (.conjIntro (.conjLeft second)
    (PairFilter.changeLog _ back (pairStep right (.conjRight second))))


end ServiceRows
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