import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterMinLaw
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace LeastLeaf
open Ledger
open Path.Retain
open Forward (issuing tickets respond)
open Theory.Compile.TowerReplay (rules)



namespace Journal
open Service.Least (Initial.pivotAt Initial.pagesAfter Initial.nextLog Initial.nextTrees Initial.nextValue)
open Service.Least.Initial.Journal (bookAt tokens proofsAt)
open RowBatch (kept)
open Ledger.Minimum (savedFrame question)
open Travel (snoc)

def initial (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels tape a w ctx xs cs t : Term n) :
    Proof Δ (law k scanner A N table p b labels tape a w ctx xs cs t .zero) := by
  let Φ := Service.Least.Drawing.basis k A N p b w
  let Ψ := invariant k scanner A N table p b labels tape a w ctx xs cs .zero t
  have h : Proof (Ψ :: Φ :: Δ) Ψ := .logical (.premise .zero)
  have eq := Service.Least.Initial.Journal.zero (Δ := Ψ :: Φ :: Δ) k A t N p b w
  have el := mapOne .leftCode (mapOne .leftCode eq)
  have es := mapOne .rightCode eq
  have ex := mapOne .leftCode (mapOne .rightCode (mapOne .leftCode eq))
  have ec := mapOne .rightCode (mapOne .rightCode (mapOne .leftCode eq))
  exact .impIntro (.impIntro (.conjIntro
    (Service.Least.Drawing.transfer el es ex ec (.conjLeft h))
    (transfer el es ex ec (.conjRight h))))

def step {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (ih : Proof Δ (law k scanner A N table p b labels tape a w ctx xs cs t i)) :
    Proof Δ (law k scanner A N table p b labels tape a w ctx xs cs t (.unary .succ i)) := by
  let Φ := Service.Least.Drawing.basis k A N p b w
  let Ψ := invariant k scanner A N table p b labels tape a w ctx xs cs .zero t
  have h : Proof (Ψ :: Φ :: Δ) Φ := .logical (.premise (.succ .zero))
  have old := Proof.impElim (Proof.impElim (PRA.under Ψ (PRA.under Φ ih)) h) (.logical (.premise .zero))
  have eq := Service.Least.Initial.Journal.step (Δ := Ψ :: Φ :: Δ) k A i t N p b w
  have run := Proof.conjLeft old
  exact .impIntro (.impIntro (.conjIntro
    (Service.Least.Drawing.assemble eq (Service.Least.Drawing.tick member h run))
    (assemble eq (advanceLayer A run (.conjRight old)))))

def inductionProof (k : Nat) (scanner : Program 3) {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (N table p b labels tape a w ctx xs cs t i : Term n) :
    Proof Δ (law k scanner A N table p b labels tape a w ctx xs cs t i) := by
  let Φ := law k scanner A (rise N) (rise table) (rise p) (rise b) (rise labels) (rise tape)
    (rise a) (rise w) (rise ctx) (rise xs) (rise cs) (rise t) (.var 0)
  have all : Proof Δ (.all Φ) := by
    refine .induction Φ (freeLaw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [Φ,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [Φ,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step member (.logical (.premise .zero)))
  simpa only [Φ,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def build {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) (i : Term n)
    (old : Proof Δ (Service.Least.Drawing.archiveState k scanner N table p b labels a log shelf))
    (h : Proof Δ (Service.Least.Initial.seedInput k A N table p b log w d c))
    (safe : Proof Δ (assets k N table p b log shelf labels tape w ctx xs cs))
    (allow : Proof Δ (Refill.allowed k (Cert.pointer c))) :
    let t := Service.Least.Initial.Journal.run k A i (Service.Least.Drawing.seed A log shelf w d c) N p b w
    Proof Δ (packed k A N table p b labels tape w ctx xs cs i t) := by
  have id := Proof.conjLeft (Proof.conjLeft (Proof.conjLeft safe))
  have e := Proof.conjRight h
  have budget := Proof.conjLeft (Proof.conjRight (Proof.conjRight e))
  have base : Proof Δ (Service.Least.Drawing.basis k A N p b w) :=
    .conjIntro id (.conjIntro (.conjLeft h) (.conjIntro (.conjLeft e) budget))
  have books := Proof.conjRight (Proof.conjRight (Proof.conjLeft old))
  have law₀ := inductionProof (Δ := Δ) k scanner member N table p b labels tape a w ctx xs cs
    (Service.Least.Drawing.seed A log shelf w d c) i
  exact .conjRight (.impElim (.impElim law₀ base)
    (.conjIntro (Service.Least.Drawing.assemble (.refl _) (Service.Least.Drawing.beginRun A id old h))
      (beginRun A (.conjLeft books) (.conjRight books) safe allow d)))

end Journal
end LeastLeaf
end Numeric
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
