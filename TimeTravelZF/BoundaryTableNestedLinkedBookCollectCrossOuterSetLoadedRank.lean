import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedIssue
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
open Denials (rank)
open Aux.Replay (sourceGrade)
open TreeScan.ClosedUse (form)

def bracket (x y : Term n) := Formula.conj (Internal.lower x y) (Internal.lower y x)

def shift (e : Proof Δ (.eq x y)) (h : Proof Δ (bracket y z)) : Proof Δ (bracket x z) :=
  .conjIntro (replaceBound e.symmEq (.refl _) (.conjLeft h))
    (replaceBound (.refl _) e.symmEq (.conjRight h))

def bottom {j : Nat} {v : Program 2} (small : j ≤ 7) :
    Proof Δ (bracket (rank (.binary (Lowering.fixed j v) .zero .zero)) .zero) := by
  let σ : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  have tag := fixedEq (xs := σ) (Δ := Δ) (p := v) j (.refl _)
  have hd₀ := (Ledger.headEqOf tag).eqTrans (headEq _ _)
  have zero := Proof.conjRight (Links.Signature.atom (replaceBound (.refl _) hd₀.symmEq
    (Raise.numeralLe j 7 small)))
  exact shift zero (.conjIntro (withinSelf _) (withinSelf _))

def mergeRanks {i₀ j₀ : Nat} (h₁ : Proof Δ (bracket x (.numeral i₀)))
    (h₂ : Proof Δ (bracket y (.numeral j₀))) :
    Proof Δ (bracket (larger x y) (.numeral (max i₀ j₀))) := by
  have hi := maxBounds (Δ := Δ) x y
  refine .conjIntro ?_ (capMax
    (extendBound (Raise.numeralLe _ _ (Nat.le_max_left i₀ j₀)) (.conjRight h₁))
    (extendBound (Raise.numeralLe _ _ (Nat.le_max_right i₀ j₀)) (.conjRight h₂)))
  by_cases h : i₀ ≤ j₀
  · rw [Nat.max_eq_right h]
    exact extendBound (.conjRight hi) (.conjLeft h₂)
  · rw [Nat.max_eq_left (Nat.le_of_not_ge h)]
    exact extendBound (.conjLeft hi) (.conjLeft h₁)

/-- Arithmetic rank bounds for the actual code built by the quotation
program. No evaluation of the (potentially huge) code is needed. -/
def quoteRank (A : Aux.F) : Proof Δ (bracket (rank (form A)) (.numeral (sourceGrade A))) := by
  let σ : Fin 2 → Term n := Fin.cases .zero (Fin.cases .zero Fin.elim0)
  match A with
  | .eq i l => exact bottom (j := 0) (by decide)
  | .mem i l => exact bottom (j := 1) (by decide)
  | .prec i l => exact bottom (j := 2) (by decide)
  | .roof i => exact bottom (j := 3) (by decide)
  | .bank i => exact bottom (j := 4) (by decide)
  | .row i l => exact bottom (j := 5) (by decide)
  | .numEq i l => exact bottom (j := 6) (by decide)
  | .lt i l => exact bottom (j := 7) (by decide)
  | .neg A =>
    have ih : Proof Δ (bracket (rank (form A)) (.numeral (sourceGrade A))) := quoteRank A
    have eq := fixedEq (Δ := Δ) (xs := σ) (p := Source.Quote.form A) 8 (.refl _)
    exact shift ((mapOne gradeCode eq).eqTrans (Denials.negRank _))
      (.conjIntro (incBound (.conjLeft ih)) (incBound (.conjRight ih)))
  | .conj A B =>
    exact shift ((mapOne gradeCode (joinEq A B)).eqTrans (Denials.pairRank _ _)) (mergeRanks (quoteRank A) (quoteRank B))
  | .ex A => exact shift ((mapOne gradeCode (existsEq A)).eqTrans (Denials.binderRank 0 _)) (quoteRank A)
  | .exN A =>
    have eq := fixedEq (Δ := Δ) (xs := σ) (p := Source.Quote.form A) 11 (.refl _)
    exact shift ((mapOne gradeCode eq).eqTrans (Denials.binderRank 1 _)) (quoteRank A)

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
