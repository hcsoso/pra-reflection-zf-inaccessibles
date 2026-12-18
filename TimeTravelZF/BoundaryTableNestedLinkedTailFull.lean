import TimeTravelZF.BoundaryTableNestedLinkedTailRun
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

def complete (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i x labels w shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let dst := Batch.Mixed.now k pol g (Ordinary.bump 4 i)
  let z := keyAt x ctx cs
  let q := Term.binary (ReturnCode.direct k) g (Block.exitCode k init rest decide g i)
  checks (labelsAfter labels w (bodyArg x)) (snapshot k dst.log dst.board)
    (TreeScan.push (source z) (savedCtx z))
    (TreeScan.push (fst (snd (snd q))) (savedXs z))
    (TreeScan.push (returnTree k z w (targetAt x) q) (savedTrees (padLabels shelf 2) z))

def establish (pre : Proof Δ (Selected.entry k init rest decide scanner a i x table log pc labels w y shelf ctx xs cs))
    (ok : Proof Δ (savedAt k init rest decide a i x log pc labels w shelf ctx cs)) :
    Proof Δ (complete k init rest decide a i x labels w shelf ctx cs) := by
  have top := Head.checkReturn pre
  have tail := restoreChecks pre ok
  exact .conjIntro (Ledger.Physical.add (.conjLeft tail) (.conjLeft top))
    (TreeCheck.add (.conjRight tail) (.conjRight top))

def rule (k : Nat) (init : Program 1) (rest service fallback scanner : Program 3)
    (a i x table log pc labels w shelf ctx xs cs next : Term n) :=
  let d := Prepare.update k service fallback
  Formula.imp (Prepare.routed k init rest d scanner a i x table log pc labels w shelf ctx xs cs next)
    (.conj (Prepare.result k init rest service fallback a i x ctx cs)
    (.conj (.imp (savedAt k init rest d a i x log pc labels w shelf ctx cs)
      (complete k init rest d a i x labels w shelf ctx cs))
      (.imp (nonzeroTerm (Annotation.left (note (keyAt x ctx cs))))
        (Restart.resumedAt k init rest d scanner a i x table log pc labels w shelf ctx cs))))

variable {service fallback : Program 3}
def derive (a i x table log pc labels w shelf ctx xs cs next : Term n) :
    Proof Δ (rule k init rest service fallback scanner a i x table log pc labels w shelf ctx xs cs next) := by
  let d := Prepare.update k service fallback
  let P := Prepare.routed k init rest d scanner a i x table log pc labels w shelf ctx xs cs next
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have status := Proof.conjRight (Proof.impElim (Prepare.run (service := service) (fallback := fallback)
    a i x table log pc labels w shelf ctx xs cs next) h)
  have pre := Prepare.enter (Prepare.realize h)
  exact .impIntro (.conjIntro (.conjLeft status)
    (.conjIntro (.impIntro (establish (PRA.under _ pre) (.logical (.premise .zero)))) (.conjRight status)))

def completeInPRA (k : Nat) (init : Program 1) (rest service fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (rule k init rest service fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact derive _ _ _ _ _ _ _ _ _ _ _ _ _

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
