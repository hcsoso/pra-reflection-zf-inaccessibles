import TimeTravelZF.CertificateSessionCutLabels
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


namespace CutFiles
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000


def inputsAt (k : Nat) (g v s labels tape table log w ctx xs cs : Term n) :=
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  Formula.conj (.eq dst.log (Series.logAt k N src.log (debit src.board) .zero 1))
    (.conj (.eq dst.board (Series.body k N src.log (debit src.board) .zero 1))
    (.conj (Identity.state k src.log src.board)
    (.conj (Inputs.inRange src.log .zero)
    (.conj (.eq (size labels) (size src.log))
      (ArithmeticSeed.rows k (header g).budget table src.log src.board log labels tape w ctx xs cs)))))

def singleTree (h : Proof Δ (inputsAt k g v s labels tape table log w ctx xs cs)) :
    let dst := Generate.decode s
    Proof Δ (ArithmeticSeed.rows k (header g).budget table dst.log dst.board log
      (padLabels labels 1) (padLabels tape 1) w ctx xs cs) := by
  let r := Generate.decode v
  let b := debit r.board
  have pages := Proof.conjLeft h
  have board := Proof.conjLeft (Proof.conjRight h)
  have body := Proof.conjRight (Proof.conjRight h)
  have sync := Proof.conjRight (Proof.conjRight body)
  have rows := Proof.conjRight sync
  have tail := Proof.conjRight rows
  have track : Proof Δ (Unary.tracking k (header g).budget table r.log r.board log (size log)
      labels w ctx xs cs) :=
    .conjIntro (.conjLeft body) (.conjIntro (.conjLeft (.conjRight body))
      (.conjIntro (.conjLeft sync) (.conjIntro (.conjLeft rows) (.conjLeft tail))))
  have paid := Unary.charge track
  have growth := Unary.roofs 1 paid
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight growth))
  have first := Refill.draw (Series.flag 0) .zero .one (.binary (Machine.upperEdges k) b .zero)
    paid (Refill.charge track (.conjRight (.conjRight tail)))
  have view := Paste.viewEq k pages board
  exact .conjIntro (Shelf.rows (.conjLeft out)
    (fun hit => Nested.change (PRA.under _ pages) (PRA.under _ board) hit))
    (.conjIntro (Tail.change view (.conjRight out))
      (.conjIntro (.conjLeft (.conjRight tail))
        (Vault.Scan.retag view (.refl _) (.refl _) (.refl _) (.refl _) first)))


open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PageGrowth (dataAt)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure)

def files (k : Nat) (g v labels tape table log shelf w ctx xs cs : Term n) :=
  let src := Generate.decode v
  let N := (header g).budget
  Formula.conj (dataAt k g v table labels log shelf)
    (.conj (PairFilter.retained k N src.log src.board labels log)
    (.conj (Vault.Scan.holds k labels tape src.log log shelf)
    (.conj (fundedPages k labels tape N src.log table log)
      (ArithmeticSeed.rows k N table src.log src.board log labels tape w ctx xs cs))))

def single (state : Proof Δ (secure k g v))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (pages : Proof Δ (.eq (Generate.decode s).log
      (savedPage (Generate.decode v).log (debit (Generate.decode v).board))))
    (board : Proof Δ (.eq (Generate.decode s).board
      (Series.body k (header g).budget (Generate.decode v).log (debit (Generate.decode v).board) .zero 1)))
    (old : Proof Δ (files k g v labels tape table log shelf w ctx xs cs)) :
    Proof Δ (files k g s (padLabels labels 1) (padLabels tape 1) table log shelf w ctx xs cs) := by
  let src := Generate.decode v
  let b := debit src.board
  have keep : ∀ {A : Formula n} {j x : Term n},
      Proof (A :: Δ) (Travel.slot src.log j x) →
      Proof (A :: Δ) (Travel.slot (Generate.decode s).log j x) := by
    intro A j x hit
    exact (mapTwo Lists.lookup (PRA.under A pages) (.refl j)).eqTrans (Travel.Birth.old (cell b .zero) hit)
  have data := Proof.conjLeft old
  have store := Proof.conjLeft data
  have book := Proof.conjLeft (Proof.conjRight data)
  have tail := Proof.conjRight old
  have checks := Proof.conjRight tail
  have funds := Proof.conjLeft (Proof.conjRight checks)
  have len := Proof.conjLeft funds
  have archive := Proof.conjRight (Proof.conjRight state)
  have ext : Proof Δ (PairFilter.retained k (header g).budget src.log src.board (padLabels labels 1) log) :=
    SetLog.advance (fun h => h) (fun hit => padKeep 1 hit) (.conjLeft tail)
  have filter := PairFilter.addPage b (PairFilter.changeLog b (.refl src.log) ext)
  have items := singleTree (k := k) (g := g) (v := v) (s := s) (labels := labels) (tape := tape)
    (table := table) (log := log) (w := w) (ctx := ctx) (xs := xs) (cs := cs)
    (.conjIntro pages (.conjIntro board (.conjIntro (.conjRight state)
      (.conjIntro pos (.conjIntro len (.conjRight (.conjRight checks)))))))
  exact .conjIntro (.conjIntro (Store.relocate pages (Store.growArchive b store))
    (.conjIntro (Book.grow (fun hit => keep hit) (Ticket.extendOne _ _) len archive store book)
      (PageTest.grow (fun hit => keep hit) store (.conjRight (.conjRight data)))))
    (.conjIntro (PairFilter.changeLog _ pages filter)
      (.conjIntro (Vault.grow (fun hit => keep hit) (Ticket.extendOne _ _) len archive store book
        (Ticket.extendOne _ _) (Vault.longer _ _) (.conjLeft checks))
        (.conjIntro (SetBirth.move pages (SetBirth.blank b .zero pos archive funds)) items)))

end CutFiles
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