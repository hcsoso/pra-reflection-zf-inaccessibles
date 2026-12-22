import TimeTravelZF.CertificateSessionCollectionFileFacts
import TimeTravelZF.CertificateSessionCollectionItemsTarget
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
namespace PositiveItem
open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 4600000
set_option maxRecDepth 8500

/-- This part of the callback needs a price inequality. It does not depend
    on the number of boundaries being positive or on the initial budget code. -/
def create (q₀ : Callback)
    (saved : Proof Δ (pairAtLevel k N p b x z u l a d))
    (live : Proof Δ (Env.live x (Env.obj y)))
    (h : Proof Δ (q₀.guard k N u y))
    (price : Proof Δ (Internal.lower N (.unary .succ (required (form q₀.source))))) :
    let after := q₀.logAt k N x z u a d log y
    let item := q₀.itemAt k N x z u l a d log y
    Proof Δ (Loaded.valid k N table p b after labels tape y (Exit.neg (form q₀.source))
      item.value item.cert) := by
  have e := Env.peakMap (Proof.conjLeft (fieldEq (Δ := Δ) (q₀.index+1) y))
  have old := issue (A₀ := q₀.source) (m₀ := q₀.index) (y := y)
    (table := table) (log := log) (labels := labels) (tape := tape)
    q₀.large saved (replaceBound (.refl _) (mapOne .succ e) live) (q₀.fit h) price
  exact Loaded.rename (negEq q₀.source) old

def law (q₀ : Callback) (k : Nat) (σ : Fin 14 → Term n) :=
  let N := σ 0
  let table := σ 1
  let p := σ 2
  let b := σ 3
  let log := σ 4
  let labels := σ 5
  let tape := σ 6
  let x := σ 7
  let z := σ 8
  let u := σ 9
  let l := σ 10
  let a := σ 11
  let d := σ 12
  let y := σ 13
  let after := q₀.logAt k N x z u a d log y
  let item := q₀.itemAt k N x z u l a d log y
  Formula.imp (.conj (pairAtLevel k N p b x z u l a d)
      (.conj (Env.live x (Env.obj y)) (q₀.guard k N u y)))
    (.imp (Internal.lower N (.unary .succ (required (form q₀.source))))
      (Loaded.valid k N table p b after labels tape y (Exit.neg (form q₀.source))
        item.value item.cert))

def proof (q₀ : Callback) (k : Nat) (σ : Fin 14 → Term n) : Proof [] (law q₀ k σ) := by
  refine .impIntro (.impIntro ?_)
  exact create q₀ (k := k) (N := σ 0) (table := σ 1) (p := σ 2) (b := σ 3) (log := σ 4)
    (labels := σ 5) (tape := σ 6) (x := σ 7) (z := σ 8) (u := σ 9) (l := σ 10)
    (a := σ 11) (d := σ 12) (y := σ 13)
    (.conjLeft (.logical (.premise (.succ .zero))))
    (.conjLeft (.conjRight (.logical (.premise (.succ .zero)))))
    (.conjRight (.conjRight (.logical (.premise (.succ .zero)))))
    (.logical (.premise .zero))

theorem guardSub {m : Nat} (σ : Fin n → Term m) (q₀ : Callback) (k : Nat) (N u y : Term n) :
    (q₀.guard k N u y).subst σ = q₀.guard k (N.subst σ) (u.subst σ) (y.subst σ) := by
  cases q₀ <;> simp only [Callback.guard]
  all_goals (subst_formulas domain reserve)
  all_goals rfl

set_option pp.maxSteps 9000 in
theorem lawSub (q₀ : Callback) (k : Nat) (σ : Fin 14 → Term n) :
    (law q₀ k Term.var).subst σ = law q₀ k σ := by
  simp only [law,Formula.subst,guardSub,Term.subst]
  (subst_formulas pairAtLevel Env.live Internal.lower Loaded.valid Callback.logAt Exit.neg required form)
  all_goals simp only [Callback.itemAt,entryAt]
  all_goals (subst_formulas Service.Least.Initial.token Loaded.pointer field Loaded.stamp
    denialTree reference Grid.indices Env.obj form)
  all_goals simp only [Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2} (q₀ : Callback)
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law q₀ k Term.var) < S.arity)
    (σ : Fin 14 → Term n) : Procedure S Δ (law q₀ k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof _ _ _) bound

end PositiveItem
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