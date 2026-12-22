import TimeTravelZF.CertificateSessionMinimumContextLeastOutput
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

open Service.Least.Drawing
open Service.Least.Initial.Journal (bookAt tokens proofsAt)
open Library.Encode (presentAt)
open Links (memberBridge)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
variable {op : Numeric.LeastLeaf.Op} {o m : Nat}


open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen (late low highMode)
open Arithmetic.PRA.Specialize Arithmetic.Certificate.Parameter
open Ledger.Minimum (savedFrame question)
open Initial (memo)
def facts (A : Aux.F) (t r : Term n) :=
  let z := Links.target t r
  Formula.conj (.eq (Annotation.left t) .zero)
    (.conj (late z).neg (.conj (.eq (Service.mode t) (.numeral 2))
      (.conj (Minimum.Gate.matchesRow A (sourceF r) (Annotation.frame t) (Links.context r))
        (.conj (.eq (.unary (Minimum.Gate.code A) z) .one)
          (Internal.lower (Travel.credit (Annotation.pivot t)) (required (sourceF r)))))))

def memoFacts (k : Nat) (A : Aux.F) (N x z u a d w j xs log : Term n)
    (budget : Proof Δ (Internal.lower N (required (Minimum.goal A)))) :
    let t := memo k N x z u a d (savedFrame j w) xs
    let r := reference log (question A) (Minimum.contextAt A j) .zero .zero
    Proof Δ (facts A t r) := by
  let t := memo k N x z u a d (savedFrame j w) xs
  let r := reference log (question A) (Minimum.contextAt A j) .zero .zero
  have gate := Initial.gateAt (Δ := Δ) A j w log x z x (Birth.roof a N (Grid.indices x))
    (Birth.roof d N (Grid.indices z)) (Prefix.Check.body k u) (Birth.roof a N (Grid.indices x)) xs
  have row := Proof.conjRight gate
  have pivot := Annotation.head (Annotation.tail (Annotation.tail (Annotation.tail
    (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t)))))))
  have credit := leftField (rightField (rightField pivot))
  have pay := replaceBound credit.symmEq (mapOne .succ (mapOne gradeCode (Proof.conjLeft row).symmEq))
    (withinPrev (Initial.budgetAt A budget))

  have mode := Service.two A (t := t) (r := r) row
  have pass : Proof Δ (.eq (.unary (Minimum.Gate.code A) (Links.target t r)) .one) := by
    rw [← Minimum.Gate.subst] at row
    exact (Minimum.Gate.equation A _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
      ((Test.correct _ (Minimum.Gate.free A)).give row)
  refine .conjIntro (.conjLeft gate) (.conjIntro (.impIntro ?_) (.conjIntro mode
    (.conjIntro row (.conjIntro pass pay))))
  exact low (m := 2) (by decide) (replaceBound (PRA.under _ mode) (.refl _)
    (highMode (.logical (.premise .zero))))

def memoLaw (k : Nat) (A : Aux.F) (σ : Fin 10 → Term n) :=
  let t := memo k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (savedFrame (σ 7) (σ 6)) (σ 8)
  let r := reference (σ 9) (question A) (Minimum.contextAt A (σ 7)) .zero .zero
  Formula.imp (Internal.lower (σ 0) (required (Minimum.goal A))) (facts A t r)

def memoProof (k : Nat) (A : Aux.F) : Proof [] (memoLaw k A Term.var) :=
  .impIntro (memoFacts k A (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
    (.var 6) (.var 7) (.var 8) (.var 9) (.logical (.premise .zero)))

theorem memoSub (k : Nat) (A : Aux.F) (σ : Fin 10 → Term n) :
    (memoLaw k A Term.var).subst σ = memoLaw k A σ := by
  (subst_formulas memoLaw)
  all_goals simp only [Term.subst]
  all_goals rfl

def memoAt {S : Slot 2} (A : Aux.F) (cap : Slot.formulaPeak (memoLaw k A Term.var) < S.arity)
    (σ : Fin 10 → Term n) : Procedure S Δ (memoLaw k A σ) := by
  rw [← memoSub]
  exact .fixed σ (memoProof k A) cap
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
