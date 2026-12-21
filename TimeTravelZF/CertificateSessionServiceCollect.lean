import TimeTravelZF.CertificateSessionInsertLog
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
open Support.Check.Origin (colHole collectionGrades)
open Support.Check.Scope (collectForm)
open Pages Pages.Collect in
def pageStored (step : Proof Δ (pairData k g s t))
    (old : Proof Δ (prepared k (header g).budget a v h (Generate.decode s))) :
    let N := (header g).budget
    let src := Generate.decode s
    let dst := Generate.decode t
    let past := firstPage k N src
    Proof Δ (Support.stored N (fst (snapshot k dst.log dst.board)) (Pages.page k N dst)
      (Ordinary.bump 2 v) (Ordinary.bump 2 h) .one (Prefix.Check.body k past)) := by
  let N := (header g).budget
  let src := Generate.decode s
  let dst := Generate.decode t
  let p := src.log
  let b := debit src.board
  let past := firstPage k N src
  have data := step
  have eq := Proof.conjLeft (Proof.conjRight data)
  have pos := (Frame.debitWidth k src.board).eqTrans (Proof.conjLeft (Proof.conjRight old))
  have clock := Proof.conjRight (Proof.conjRight old)
  have pos₁ := (Series.next (Δ := Δ) k N p b .zero 0).eqTrans (mapOne .succ pos)
  have time₁ := (Target.appendSize p b).eqTrans (mapOne .succ clock)
  have slot := (mapTwo Lists.lookup (Proof.conjLeft data) time₁.symmEq).eqTrans
    (Series.archived (l := 1) (h := 2) k N p b .zero (by decide))
  have len : Proof Δ (.eq (Travel.width (Prefix.Check.body k past)) (Ordinary.bump 4 v)) :=
    (Birth.pageSize (Δ := Δ) (k := k) (u := past) (past := Prefix.Check.body k past)
      (pairFields.left _ _)).eqTrans pos₁
  have last := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  have a₀ := inSeries N p 1 last
  have a₁ := normalize pos clock (Series.ordinaryAt (l := 0) (h := 1) k N p b .zero (by decide))
  have b₀ := inSeries N dst.log 1 (onBoard eq (inSeries N p 2 last))
  have b₁ := inSeries N dst.log 1 (onBoard eq (normalize pos clock
    (Series.ordinaryAt (l := 0) (h := 2) k N p b .zero (by decide))))
  have b₂ := inSeries N dst.log 1 (onBoard eq (normalize pos₁ time₁
    (Series.ordinaryAt (l := 1) (h := 2) k N p b .zero (by decide))))
  exact .conjIntro (pageSlot k _ slot) (.conjIntro len (.conjIntro (projected a₀)
    (.conjIntro (projected a₁) (.conjIntro (projected b₀)
      (.conjIntro (projected b₁) (projected b₂))))))


def collected (k : Nat) (g v₀ v₂ v₄ log labels pc w x : Term n) :=
  let src := Generate.decode v₀
  let mid := Generate.decode v₂
  let dst := Generate.decode v₄
  let N := (header g).budget
  let j := firstArg x
  let c := matrixAt x
  Formula.conj (serviceAt 5 k N log pc (colHole j c) w (Ordinary.bump 2 (width k src.board))
      (pair j c) (Ordinary.bump 2 (size src.log)) mid)
    (PairFilter.retained k N dst.log dst.board (padLabels labels 7)
      (Collection.serviceLog k N log pc w x src mid))

def collect (pc c₀ a : Term n)
    (step : Proof Δ (matchesRow (Generate.decode v₁)
      (History.Insertion.issue k (header (Launch.root k c₀ a)) (Generate.decode v₀) (CollectRequest.anchorAt (Launch.root k c₀ a) (pt w (firstArg x))))))
    (left : Proof Δ (pairData k (Launch.root k c₀ a) v₁ v₂))
    (right : Proof Δ (pairData k (Launch.root k c₀ a) v₂ v₃))
    (back : Proof Δ (.eq (Generate.decode v₄).log (Generate.decode v₃).log))
    (env : Proof Δ (Env.live (width k (Generate.decode v₀).board) (Env.obj w)))
    (fuel : Proof Δ (Ordinary.entry (Generate.decode v₀).board (Travel.Funding.depth x)))
    (facts₀ : Proof Δ (Collection.facts w ctx x))
    (full : Proof Δ (Collection.funded k (header (Launch.root k c₀ a)).budget (Generate.decode v₀).log (Generate.decode v₀).board x ctx cs))
    (cap : Proof Δ (SetKeys.firstBound k v₀ w x))
    (old : Proof Δ (PairFilter.retained k (header (Launch.root k c₀ a)).budget (Generate.decode v₀).log (Generate.decode v₀).board labels log)) :
    Proof Δ (collected k (Launch.root k c₀ a) v₀ v₂ v₄ log labels pc w x) := by
  let g := Launch.root k c₀ a
  let src := Generate.decode v₀
  let dst := Generate.decode v₂
  let v := Ordinary.bump 2 (width k src.board)
  let h := Ordinary.bump 2 (size src.log)
  let j := firstArg x
  let c := matrixAt x
  let kind := tagTerm 5 (pair j c)
  have paid := Proof.conjLeft (Proof.conjRight full)
  have costs := collectionGrades paid
  have credit := Support.Check.Origin.Weight.credit TriggerKeys.swapFirst
    (Proof.conjLeft (Proof.conjRight facts₀)) (Proof.conjRight costs)
  have origin := Support.Check.Origin.admit w v 5 (Support.Check.Origin.collectionFact
    (padLabels labels 7) (Env.obj w) h (Proof.conjLeft costs) credit)
  have shape := Support.Check.Scope.build w h 5 (collectForm (Collection.scopeAt env facts₀))
  have archived := pageStored left (Pages.Collect.draw step)
  have hx : Proof Δ (inBoard k src.board (pt w (firstArg x))) := Env.everyIndex env _
  have hi := replaceBound (.refl _) (Frame.debitLevel hx).symmEq cap
  have top := Collection.topAnchor (Launch.readRoot (Δ := Δ) k c₀ a).height (Batch.chargedLive hx) hi
  have edge := Pages.Collect.extraDomain step (Batch.chargedLive hx)
    (replaceBound (Proof.conjRight top).symmEq (.refl _) hi)
  have room := Pages.Collect.room step fuel
  have enough := replaceBound (pageFuel k _).symmEq (.refl _) room
  have read := Support.Check.canonical (.conjIntro archived (.conjIntro enough (.impIntro (PRA.under _ edge))))
  have ev := (mapOne .succ (mapOne .succ (Frame.debitWidth (Δ := Δ) k src.board))).eqTrans
    (Support.Check.savedRep w v kind h).symmEq
  have demand := Support.Check.refit ev (savedKey w v kind h).symmEq
    (Support.Check.savedChoice w v h j c).symmEq read
  have cond := Support.Check.collect demand (Support.Check.savedTag w v h (pair j c) 5)
  have grow : Proof Δ (PairFilter.retained k (header g).budget src.log src.board (padLabels labels 7) log) :=
    SetLog.advance (fun h => h) (fun hit => padKeep 7 hit) old
  have first := pairStep left (initial step grow)
  have log₁ := Collect.Shared.Reentry.SetWrite.registerSet (src₀ := dst) (j := 5)
    (by decide) (by decide) pc (colHole j c) (SetBirth.mode 4 k _ _ _ _ _ _ _)
    first cond origin shape (savedLive _ _ _ (nodeLive _ _))
  exact .conjIntro (.conjLeft log₁)
    (PairFilter.changeLog _ back (pairStep right (.conjRight log₁)))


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