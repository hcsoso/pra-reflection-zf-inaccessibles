import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedCollectBind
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

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
variable {input₀ : Term n}

def Callback.logAt (d₀ : Callback) (k : Nat) (N x z u a d log y : Term n) :=
  logged (d₀.index+1) k N x z u a d log y (form d₀.source)

def Callback.itemAt (d₀ : Callback) (k : Nat) (N x z u l a d log y : Term n) :=
  entryAt (d₀.index+1) k N x z u l a d log y (form d₀.source)

def Callback.register (d₀ : Callback)
    (live : Proof Δ (Env.live (width k u) (Env.obj y)))
    (slot₀ : Proof Δ (Travel.slot p d u))
    (clock : Proof Δ (.eq d (.unary .succ a)))
    (h : Proof Δ (d₀.guard k N u y))
    (old : Proof Δ (PageTest.holds (program k) N p log)) (x z : Term n) :
    Proof Δ (PageTest.holds (program k) N p (d₀.logAt k N x z u a d log y)) := by
  let t := stamp (d₀.index+1) k N x z u a d y
  let r := reference log (form d₀.source) .zero .zero .zero
  have pivot := Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))))
  have time := (mapOne .leftCode (mapOne .rightCode (Annotation.head pivot))).eqTrans
    (Birth.timeEq _ _ _)
  have pos := (Fresh.indexAt (Δ := Δ) t r).eqTrans ((mapOne .succ time).eqTrans clock.symmEq)
  have hit := (mapTwo Lists.lookup (.refl p) pos).eqTrans slot₀
  have fr := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail pivot)))
  exact PageTest.append old (install (t := t) (r := r) (Inputs.value hit)
    (d₀.record h live (modeOf d₀.index k N x z u a d y) fr))

def Callback.issued (d₀ : Callback) (k : Nat) (scanner : Program 3)
    (input₀ N table p b log labels tape shelf x z u l a d y : Term n) :=
  let after := d₀.logAt k N x z u a d log y
  let r₀ := d₀.itemAt k N x z u l a d log y
  Formula.conj (Loaded.valid k N table p b after labels tape y (Exit.neg (form d₀.source)) r₀.value r₀.cert)
    (.conj (Journal.filed k scanner input₀ N table p labels tape after (snoc shelf .zero))
      (PageTest.holds (program k) N p after))

def Callback.create (d₀ : Callback) (j : Nat)
    (pair₀ : Proof Δ (pairAtLevel (j+1) (header (SourceBudget.input (j+1) input₀)).budget p b x z u l a d))
    (live : Proof Δ (Env.live x (Env.obj y)))
    (h : Proof Δ (d₀.guard (j+1) (header (SourceBudget.input (j+1) input₀)).budget u y))
    (old : Proof Δ (Journal.filed (j+1) scanner input₀ (header (SourceBudget.input (j+1) input₀)).budget
      table p labels tape log shelf))
    (audit : Proof Δ (PageTest.holds (program (j+1)) (header (SourceBudget.input (j+1) input₀)).budget p log)) :
    Proof Δ (d₀.issued (j+1) scanner input₀ (header (SourceBudget.input (j+1) input₀)).budget
      table p b log labels tape shelf x z u l a d y) := by
  have link := ChoiceBatch.unpack (Proof.conjLeft pair₀)
  have clock := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight pair₀)))
  have e := Env.peakMap (Proof.conjLeft (fieldEq (Δ := Δ) (d₀.index+1) y))
  have record₀ := issue (A₀ := d₀.source) (m₀ := d₀.index) (y := y)
    (table := table) (log := log) (labels := labels) (tape := tape)
    d₀.large pair₀ (replaceBound (.refl _) (mapOne .succ e) live) (d₀.fit h) (d₀.price j input₀)
  exact .conjIntro (Loaded.rename (negEq d₀.source) record₀)
    (.conjIntro (Journal.add d₀.large x z y (form d₀.source) link.past clock old)
      (d₀.register (replaceBound (Proof.conjLeft (Proof.conjRight pair₀)).symmEq (.refl _) (withinNext live)) link.past clock h audit x z))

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
