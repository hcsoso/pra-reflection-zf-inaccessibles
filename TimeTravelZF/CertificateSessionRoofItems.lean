import TimeTravelZF.CertificateSessionDirectRows
import TimeTravelZF.CertificateSessionPermitChallengeRead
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
namespace RoofItems
open Arithmetic.Certificate.Parameter

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Geometry renaming holds → geometryAt, subHolds → geoSub
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.IndexedDraw renaming result → drawData
open Aux.Boundary (higher)
variable {v₁ : Term n}

def locateAt (row : Proof Δ (boundary k t r))
    (before : Proof Δ (geometryAt k v₀)) (after : Proof Δ (geometryAt k v₁))
    (step : Proof Δ (drawData k g v₀ v₁ (index t)))
    (incoming : let src := Generate.decode v₀
                Proof Δ (challenge .roofs k (header g).budget table src.log src.board log labels t x c)) :
    let src := Generate.decode v₀
    let dst := Generate.decode v₁
    Proof Δ (position k dst.log dst.board (lhs x) (width k src.board) (index t)) := by
  let src := Generate.decode v₀
  let dst := Generate.decode v₁
  have old := Proof.conjRight (Proof.conjLeft before)
  have fresh := Proof.conjRight (Proof.conjLeft after)
  have inside := afterCopy .zero (.conjLeft (.conjLeft (.conjRight old)))
    (copiedEdge .zero row incoming) row
  have board := Proof.conjLeft (Proof.conjRight step)
  have paid := Frame.atDebit inside
  have birth := Permanent.intermediate (header g).budget src.log
    (.conjLeft paid) (.conjLeft (.conjRight paid)) (.conjRight (.conjRight paid))
  have interval := Command.betweenEq board (Selector.actualBetween (Frame.debitWidth k src.board) birth)
  have edges := Proof.conjRight interval
  have ordered := Proof.conjLeft (Proof.conjLeft (Proof.conjRight fresh))
  have diag := Proof.conjLeft (Proof.conjRight after)
  have top := topAt (k := k) (j := index t) (N := (header g).budget) (p := src.log)
    (b := debit src.board) (c := Series.flag 0) dst.log board
  have e := Frame.debitWidth (Δ := Δ) k src.board
  have ceil : Proof Δ (Facts.ceiling (snapshot k dst.log dst.board) (width k src.board)) :=
    .conjIntro (replaceBound (.refl _) (mapOne .succ e) (.conjLeft top))
      ((Proof.conjLeft (Ledger.reflex _ e)).symmEq.eqTrans (Proof.conjRight top))
  exact .conjIntro (Depth.Color.Checked.read diag (.conjLeft ceil)) (.conjIntro ceil
    (.conjIntro (bounds _ ordered (.conjRight edges)) (bounds _ ordered (.conjLeft edges))))


def moveDenial (state : Proof Δ (secure k g v₀))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v₀).log .zero))
    (len : Proof Δ (.eq (size labels) (size (Generate.decode v₀).log)))
    (step : Proof Δ (drawData k g v₀ v₁ q))
    (old : let src := Generate.decode v₀
           Proof Δ (SetReply.certified k (header g).budget table src.log src.board log labels w f x c)) :
    let dst := Generate.decode v₁
    Proof Δ (SetReply.certified k (header g).budget table dst.log dst.board log (padLabels labels 1) w f x c) := by
  let src := Generate.decode v₀
  have one := oneProof old
  have track : Proof Δ (Unary.tracking k (header g).budget table src.log src.board log (size log)
      labels w (TreeScan.push f .zero) (TreeScan.push x .zero) (TreeScan.push c .zero)) :=
    .conjIntro (.conjRight state) (.conjIntro pos
      (.conjIntro len (.conjIntro (.conjLeft one) (.conjLeft (.conjRight one)))))
  have h := Unary.append (Series.flag 0) q .one
    (.binary (Machine.upperEdges k) (debit src.board) q) (Unary.charge track)
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  have pages := Proof.conjLeft step
  have board := Proof.conjLeft (Proof.conjRight step)
  have shelf := Shelf.rows (.conjLeft out)
    (fun hit => Nested.change (PRA.under _ pages) (PRA.under _ board) hit)
  have checks := Tail.change (Paste.viewEq k pages board) (.conjRight out)
  have head := Proof.conjLeft (Parametric.Checked.take (Minimum.Reply.front shelf))
  have phys := Minimum.Reply.front (Proof.conjLeft checks)
  have tree := Minimum.Reply.front (Proof.conjRight checks)
  exact .conjIntro (Parametric.relabel (Parametric.ownerEq (.conjLeft old)) (.refl _) (.refl _) head)
    (.conjIntro (.conjIntro ((Ledger.Physical.testEq _ _ _ _).symmEq.eqTrans phys)
      ((TreeCheck.testEq _ _ _ _ _).symmEq.eqTrans tree)) (.conjRight (.conjRight old)))

def denialVault
    (no : Proof Δ (nonzeroTerm (Annotation.left (note (Cert.pointer c)))))
    (h : Proof Δ (SetReply.certified k N table p b log labels w (Exit.neg goalAt) x c)) :
    Proof Δ (Loaded.valid k N table p b log labels tape w (Exit.neg goalAt) x c) := by
  have old := Proof.conjLeft h
  exact .conjIntro old (.conjIntro (.conjRight h)
    (.conjIntro (Mobile.negative (Links.formulaEq (.refl _)) old)
    (.conjIntro (Left.ReserveCheck.denial old (.refl _) (.impIntro (.absurd
      (.impElim (PRA.under _ no) assumeEq))))
      (Check.denial old (.refl _) (.impIntro (.absurd
      (.impElim (PRA.under _ no) assumeEq)))))))

end RoofItems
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
