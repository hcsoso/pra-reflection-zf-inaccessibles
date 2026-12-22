import TimeTravelZF.CertificateSessionMinimumContextLeastRoofs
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

namespace StaticLeast
open Service.Least
open Ledger Path.Retain Reindex
open Service.Least.Drawing (basis stack stashAt appendRecords)
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

def secured (k : Nat) (N p b labels log : Term n) :=
  Formula.conj (PairFilter.retained k N p b labels log) (PageTest.holds (Collect.program k) N p log)

def retained (k : Nat) (N table p b labels log shelf : Term n) :=
  Formula.conj (.eq (size labels) (size p))
    (.conj (secured k N p b labels log)
      (.conj (Store.holds k N table p log shelf) (Book.holds k labels p log shelf)))

def move (pages : Proof Δ (.eq P p)) (tape : Proof Δ (.eq L labels)) (B : Term n)
    (old : Proof Δ (retained k N table p b labels log shelf)) :
    Proof Δ (retained k N table P B L log shelf) := by
  have h := Proof.conjRight old
  have both := Proof.conjRight h
  have secure := Proof.conjLeft h
  have audit := PageTest.grow (op := Collect.program k)
    (fun h => BankTrace.replaceSlot (PRA.under _ pages) h) (.conjLeft both) (.conjRight secure)
  have safe := PairFilter.changeLog B pages (Proof.conjLeft secure)
  have len := (mapOne Lists.size tape).eqTrans ((Proof.conjLeft old).eqTrans (mapOne Lists.size pages).symmEq)
  have book := mapTwo .pairCode (mapTwo .pairCode tape (mapTwo .pairCode (Proof.refl .zero)
    (mapTwo .pairCode pages (Proof.refl log)))) (Proof.refl shelf)
  refine .conjIntro len (.conjIntro (.conjIntro (.conjIntro (.conjLeft safe) ?_) audit)
    (.conjIntro (Store.relocate pages (.conjLeft both))
      ((mapTwo (Inputs.check (Book.test k)) (.refl _) book).eqTrans (.conjRight both))))
  exact (mapTwo (Inputs.check (Entries.step (SetLog.filter Support.Check.Origin.inspect))) (.refl _)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _) tape))).eqTrans (.conjRight safe)

def push (B : Term n) (id : Proof Δ (Identity.archive k p))
    (old : Proof Δ (retained k N table p b labels log shelf)) :
    Proof Δ (retained k N table (savedPage p b) B (Travel.snoc labels .zero) log shelf) := by
  have h := Proof.conjRight old
  have both := Proof.conjRight h
  have secure := Proof.conjLeft h
  have audit := PageTest.grow (op := Collect.program k)
    (fun h => Travel.Birth.old (Source.cell b .zero) h) (.conjLeft both) (.conjRight secure)
  have len := Proof.conjLeft old
  have prior := SetLog.advance (t := snapshot k (savedPage p b) B) (fun h => h)
    (fun h => Travel.Birth.keep .zero h) (PairFilter.addPage B (.conjLeft secure))
  have sz := (Travel.Birth.length labels .zero).eqTrans
    ((mapOne .succ len).eqTrans (Target.appendSize p b).symmEq)
  exact .conjIntro sz (.conjIntro (.conjIntro prior audit)
    (.conjIntro (Store.growArchive b (.conjLeft both))
      (Book.grow (fun h => Travel.Birth.old (Source.cell b .zero) h) (Ticket.extendOne _ _) len id
        (.conjLeft both) (.conjRight both))))

def result (k : Nat) (N table p b labels log shelf i : Term n) :=
  retained k N table (Series.Dynamic.pagesAt k N p b i) (Series.Dynamic.boardAt k N p b i)
    (Labels.blanks labels (.unary .succ i)) log shelf

def law (k : Nat) (N table p b labels log shelf i : Term n) :=
  Formula.imp (Identity.state k p b) (.imp (retained k N table p b labels log shelf)
    (result k N table p b labels log shelf i))

def first (id : Proof Δ (Identity.state k p b)) (old : Proof Δ (retained k N table p b labels log shelf)) :
    Proof Δ (result k N table p b labels log shelf .zero) := by
  have tag := (Labels.addBlank (Δ := Δ) labels .zero).eqTrans
    (mapTwo Arithmetic.Program.Batch.extend (.refl _) (Labels.noBlanks _))
  exact move (Series.Dynamic.initialPages _ _ _ _) tag _ (push b (.conjRight id) old)

def step (id : Proof Δ (Identity.state k p b))
    (old : Proof Δ (result k N table p b labels log shelf i)) :
    Proof Δ (result k N table p b labels log shelf (.unary .succ i)) := by
  have now := Proof.impElim (Batch.Roofs.identityAll k N p b i) id
  exact move (Series.Dynamic.nextPages _ _ _ _ _) (Labels.addBlank _ _) _
    (push b (.conjRight now) old)

theorem free (k : Nat) (N table p b labels log shelf : Term n) :
    QuantifierFree (retained k N table p b labels log shelf) :=
  .conj (.eq _ _) (.conj (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))
    (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _)))

open Ledger.Minimum (savedFrame question contextAt)
open Initial (memo newLog)

def page (mode : Proof Δ (.eq (Service.mode t) (.numeral 2)))
    (audit : Proof Δ (PageTest.holds (Collect.program k) N p log)) :
    Proof Δ (PageTest.holds (Collect.program k) N p (snoc log (Links.target t r))) := by
  refine PageTest.append audit (Collect.install (t := t) (r := r) (.refl _) ?_)
  apply Proof.impIntro
  exact .conjIntro (.impIntro (.absurd (.impElim (Anchor.distinct 2 7 (by decide))
    ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq))))
    (.conjIntro (.impIntro (.absurd (.impElim (Anchor.distinct 2 8 (by decide))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq))))
    (.impIntro (.absurd (.impElim (Anchor.distinct 2 9 (by decide))
      ((PRA.under _ (PRA.under _ mode.symmEq)).eqTrans assumeEq)))))

def appendSafe {A : Aux.F}
    (x z u a d w j xs : Term n)
    (old : Proof Δ (secured k N p b labels log)) :
    Proof Δ (secured k N p b labels
      (newLog k N x z u a d log (savedFrame j w) xs (question A) (Minimum.contextAt A j))) := by
  let t := memo k N x z u a d (savedFrame j w) xs
  let r := reference log (question A) (Minimum.contextAt A j) .zero .zero
  have gate := Initial.gateAt (Δ := Δ) A j w log x z x (Birth.roof a N (Grid.indices x))
    (Birth.roof d N (Grid.indices z)) (Prefix.Check.body k u) (Birth.roof a N (Grid.indices x)) xs
  have row := Proof.conjRight gate
  exact .conjIntro (SetLog.skip (.conjLeft old) (Drawing.notSet (t := t) (r := r) (.conjLeft (.conjRight row))))
    (page (t := t) (r := r) (Service.two A (t := t) (r := r) row) (.conjRight old))

end StaticLeast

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
