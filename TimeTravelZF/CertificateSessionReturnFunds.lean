import TimeTravelZF.CertificateSessionScannedRows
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


namespace ReturnFunds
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
def pageCredit (first : Proof Δ (matchesRow (Generate.decode s)
      (History.Insertion.issue k (header g) src x)))
    (pair₁ : Proof Δ (pairData k g s t))
    (entry : Proof Δ (Ordinary.entry src.board h)) :
    let mid := Generate.decode t
    Proof Δ (Internal.lower (fst (snd (snd (Pages.page k (header g).budget mid)))) (.numeral 2)) := by
  let N := (header g).budget
  let b := debit src.board
  let mid := Generate.decode t
  have len : Proof Δ (Internal.lower (Frame.fuel src.board) (.numeral 5)) :=
    extendBound (.conjRight entry) (Ordinary.liftBy 5 (fitOfGap (zeroAdd (Ordinary.twice (Ordinary.twice h)))))
  have ctl := (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (Proof.conjLeft (Proof.conjRight first))))).eqTrans
    ((History.Insertion.control k N src.log b x (Permanent.level k b x)).eqTrans (controlEq (.refl b)))
  have cost := (Proof.impElim (zeroCases _) (Ordinary.live entry)).eqTrans
    (mapOne .succ (leftField ctl).symmEq)
  have spend := Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight
    pair₁)))
  have room := Ordinary.spend (Proof.conjLeft spend) (Ordinary.spend cost len)
  have fresh := Cutting.savedCost k N mid (positiveOf (withinPrev (withinPrev room)))
  exact replaceBound (Opening.Birth.pageFuel _ _).symmEq (.refl _)
    (Ordinary.spend (Proof.conjLeft fresh) room)

def establish (pc w c : Term n) (old : Proof Δ (Credit.funded log))
    (first : Proof Δ (matchesRow (Generate.decode s)
      (History.Insertion.issue k (header g) src x)))
    (pair₁ : Proof Δ (pairData k g s t))
    (entry : Proof Δ (Ordinary.entry src.board h)) :
    Proof Δ (Credit.funded (InsertRows.finalLog k g s t log pc w c src)) := by
  have left := Credit.register k (header g).budget pc (leftHole c)
    (Generate.decode s) old
    (Credit.otherMode (j := 3) (by decide) (Support.Check.savedTag w (width k src.board) (size src.log) c 3) _ _)
  exact Credit.register k (header g).budget pc (rightHole c)
    (Generate.decode t) left
    (.impIntro (.impIntro (PRA.under _ (PRA.under _ (positiveOf (withinPrev (pageCredit first pair₁ entry)))))))

def seven (l : Term n)
    (steps : Proof Δ (SetPages.stages k g v s t r q o))
    (st₀ : Proof Δ (secure k g v))
    (pos₀ : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (st₁ : Proof Δ (secure k g s))
    (pos₁ : Proof Δ (Inputs.inRange (Generate.decode s).log .zero))
    (st₂ : Proof Δ (secure k g t))
    (pos₂ : Proof Δ (Inputs.inRange (Generate.decode t).log .zero))
    (old : Proof Δ (fundedPages k labels tape (header g).budget (Generate.decode v).log table log)) :
    Proof Δ (fundedPages k (padLabels (snoc labels l) 6) (padLabels tape 7)
      (header g).budget (Generate.decode q).log table log) := by
  have left := Proof.conjRight steps
  have right := Proof.conjRight left
  have three := SetBirth.triple (src := Generate.decode v) (dst := Generate.decode s)
    (g := g) l (Proof.conjLeft steps) (.conjRight st₀) pos₀ old
  have five := PairFunding.carry (g := g) (v := s) (s := t)
    (Proof.conjLeft left) (.conjRight st₁) pos₁ three
  have all := PairFunding.carry (g := g) (v := t) (s := r)
    (Proof.conjLeft right) (.conjRight st₂) pos₂ five
  exact SetBirth.move (Proof.conjRight right) all

def result (k : Nat) (g v s t q table log labels tape pc w x : Term n) :=
  let N := (header g).budget
  let src := Generate.decode v
  let mid := Generate.decode t
  let pages := (Generate.decode q).log
  let c := bodyArg x
  Formula.conj
    (SetBirth.funds k (labelsAfter labels w c) (padLabels tape 7) N pages table
      (InsertRows.finalLog k g s t log pc w c src))
    (SetBirth.funds k (padLabels labels 7) (padLabels tape 7) N pages table
      (Collection.serviceLog k N log pc w x src mid))

def both (pc w : Term n)
    (steps : Proof Δ (SetPages.stages k g v s t r q o))
    (pair₁ : Proof Δ (pairData k g s t))
    (st₀ : Proof Δ (secure k g v))
    (pos₀ : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (st₁ : Proof Δ (secure k g s))
    (pos₁ : Proof Δ (Inputs.inRange (Generate.decode s).log .zero))
    (st₂ : Proof Δ (secure k g t))
    (pos₂ : Proof Δ (Inputs.inRange (Generate.decode t).log .zero))
    (old : Proof Δ (fundedPages k labels tape (header g).budget (Generate.decode v).log table log))
    (paid : Proof Δ (Credit.funded log))
    (entry : Proof Δ (Ordinary.entry (Generate.decode v).board (Travel.Funding.depth x))) :
    Proof Δ (result k g v s t q table log labels tape pc w x) := by
  let src := Generate.decode v
  let mid := Generate.decode t
  let c := bodyArg x
  have ins := seven (Support.Check.Origin.label c (Env.obj w)) steps st₀ pos₀ st₁ pos₁ st₂ pos₂ old
  have col := seven .zero steps st₀ pos₀ st₁ pos₁ st₂ pos₂ old
  have pay := establish (src := src) pc w c paid (Proof.conjLeft steps) pair₁ entry
  have other := Credit.register k (header g).budget pc
    (Support.Check.Origin.colHole (firstArg x) (matrixAt x)) mid paid
    (Credit.otherMode (j := 5) (by decide) (Support.Check.savedTag w
      (Ordinary.bump 2 (width k src.board)) (Ordinary.bump 2 (size src.log))
        (pair (firstArg x) (matrixAt x)) 5) _ _)
  exact .conjIntro (.conjIntro pay (.conjRight (SetBirth.extend _ (SetBirth.extend _ ins))))
    (.conjIntro other (.conjRight (SetBirth.extend _ col)))


end ReturnFunds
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