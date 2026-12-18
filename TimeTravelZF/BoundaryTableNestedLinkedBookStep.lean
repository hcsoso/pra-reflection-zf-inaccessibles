import TimeTravelZF.BoundaryTableNestedLinkedBookState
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

def nextState (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w shelf ctx cs : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let j := Ordinary.bump 4 i
  let code := Block.exitCode k init rest decide g i
  let out := finalLog k pol g i log pc w (bodyArg x) src
  let z := keyAt x ctx cs
  let t := note z
  let q := Term.binary (ReturnCode.direct k) g code
  let pool := padLabels shelf 2
  live k init rest decide scanner a j table (.unary .succ (counter t)) (Annotation.left t)
    out (labelsAfter labels w (bodyArg x)) (ProofTree.Context.resume t) pool
    (TreeScan.push (source z) (savedCtx z))
    (TreeScan.push (fst (snd (snd q))) (savedXs z))
    (TreeScan.push (returnTree k z w (targetAt x) q) (savedTrees pool z))
    (.binary (Restart.select k) g code)

variable {service fallback : Program 3}

def transition (k : Nat) (init : Program 1) (rest service fallback scanner : Program 3)
    (a i table pc x log labels w shelf ctx xs cs next : Term n) :=
  let d := Prepare.update k service fallback
  let z := keyAt x ctx cs
  Formula.imp (live k init rest d scanner a i table pc x log labels w shelf ctx xs cs next)
    (.imp (enabled k init rest d scanner a i x w ctx)
    (.conj (returned k init rest d scanner a i x table log pc labels w (pair z shelf) shelf ctx cs)
    (.conj (Prepare.result k init rest service fallback a i x ctx cs)
    (.conj (afterBlock k init rest d a i x log pc labels w shelf)
      (.imp (nonzeroTerm (Annotation.left (note z)))
        (nextState k init rest d scanner a i x table log pc labels w shelf ctx cs))))))

def step (a i table pc x log labels w shelf ctx xs cs next : Term n) :
    Proof Δ (transition k init rest service fallback scanner a i table pc x log labels w shelf ctx xs cs next) := by
  let d := Prepare.update k service fallback
  let P := live k init rest d scanner a i table pc x log labels w shelf ctx xs cs next
  let E := enabled k init rest d scanner a i x w ctx
  let Q := nonzeroTerm (Annotation.left (note (keyAt x ctx cs)))
  have h : Proof (E :: P :: Δ) P := .logical (.premise (.succ .zero))
  have args := enter h (.logical (.premise .zero))
  have status := Proof.impElim (Prepare.run (service := service) (fallback := fallback)
    a i x table log pc labels w shelf ctx xs cs next) args
  have out := Proof.conjRight status
  have keep := carry (Prepare.enter (Prepare.realize args)) (Proof.conjLeft (Proof.conjRight h))
  have nz : Proof (Q :: E :: P :: Δ) Q := .logical (.premise .zero)
  have branch := Proof.impElim (PRA.under Q (Proof.conjRight out)) nz
  have queue := Proof.impElim (PRA.under Q (Proof.conjRight (Proof.conjLeft out))) nz
  exact .impIntro (.impIntro (.conjIntro (.conjLeft status) (.conjIntro (.conjLeft out)
    (.conjIntro (.conjLeft keep) (.impIntro (.conjIntro branch
      (.conjIntro (PRA.under Q (.conjLeft keep)) (.conjIntro (PRA.under Q (.conjRight keep)) queue))))))))

def stepInPRA (k : Nat) (init : Program 1) (rest service fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (transition k init rest service fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact step _ _ _ _ _ _ _ _ _ _ _ _ _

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
