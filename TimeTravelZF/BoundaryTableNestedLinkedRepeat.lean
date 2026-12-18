import TimeTravelZF.BoundaryTableNestedLinkedSchedule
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

namespace Prepare

variable {service fallback : Program 3}

/-- Additional local checks required when a branch turns out to be an insertion. -/
def checks (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x _table _log _pc labels w _shelf ctx xs cs : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  let s := snapshot k src.log src.board
  Formula.conj (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)
    (.conj (Ledger.Physical.aligned s ctx xs cs)
    (.conj (TreeCheck.aligned labels s ctx xs cs)
    (.conj (DiagonalRead.accepts (size (Env.obj w)) (joinCode 2 (firstArg x) (secondArg x)))
      (Internal.lower (.numeral k) (level k src.board (pt w (firstArg x)))))))

def combine {next : Term n}
    (live : Proof Δ (Restart.readyAt k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next))
    (q : Proof Δ (.eq (Block.queued k init rest decide (SourceBudget.input k a) i)
      (.ternary router (SourceBudget.input k a)
        (Batch.Mixed.reg k (Block.policyAt k init rest decide) (SourceBudget.input k a) i) next)))
    (ok : Proof Δ (checks k init rest decide scanner a i x table log pc labels w shelf ctx xs cs)) :
    Proof Δ (routed k init rest decide scanner a i x table log pc labels w shelf ctx xs cs next) := by
  have h := Proof.conjRight ok
  have r := Proof.conjRight h
  have b := Proof.conjRight r
  exact .conjIntro live (.conjIntro (.conjLeft ok) (.conjIntro (.conjLeft h)
    (.conjIntro (.conjLeft r) (.conjIntro (.conjLeft b) (.conjIntro (.conjRight b) q)))))

def again (k : Nat) (init : Program 1) (rest service fallback scanner : Program 3)
    (a i x table log pc labels w shelf ctx xs cs next : Term n) :=
  let d := update k service fallback
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest d
  let src := Batch.Mixed.now k pol g i
  let j := Ordinary.bump 4 i
  let code := Block.exitCode k init rest d g i
  let out := finalLog k pol g i log pc w (bodyArg x) src
  let z := keyAt x ctx cs
  let t := note z
  let q := Term.binary (ReturnCode.direct k) g code
  let pool := padLabels shelf 2
  Formula.imp (routed k init rest d scanner a i x table log pc labels w shelf ctx xs cs next)
    (.imp (nonzeroTerm (Annotation.left t))
    (.imp (checks k init rest d scanner a j (Annotation.left t) table out (.unary .succ (counter t))
    (labelsAfter labels w (bodyArg x)) (ProofTree.Context.resume t) pool
    (TreeScan.push (source z) (savedCtx z))
    (TreeScan.push (fst (snd (snd q))) (savedXs z))
    (TreeScan.push (returnTree k z w (targetAt x) q) (savedTrees pool z)))
      (.conj (returned k init rest d scanner a j (Annotation.left t) table out (.unary .succ (counter t))
        (labelsAfter labels w (bodyArg x)) (ProofTree.Context.resume t)
        (pair (keyAt (Annotation.left t) (TreeScan.push (source z) (savedCtx z))
          (TreeScan.push (returnTree k z w (targetAt x) q) (savedTrees pool z))) pool)
        pool (TreeScan.push (source z) (savedCtx z))
        (TreeScan.push (returnTree k z w (targetAt x) q) (savedTrees pool z)))
      (result k init rest service fallback a j (Annotation.left t)
        (TreeScan.push (source z) (savedCtx z))
        (TreeScan.push (returnTree k z w (targetAt x) q) (savedTrees pool z))))))

def twice (a i x table log pc labels w shelf ctx xs cs next : Term n) :
    Proof Δ (again k init rest service fallback scanner a i x table log pc labels w shelf ctx xs cs next) := by
  let d := update k service fallback
  let P := routed k init rest d scanner a i x table log pc labels w shelf ctx xs cs next
  let Q := nonzeroTerm (Annotation.left (note (keyAt x ctx cs)))
  have h : Proof (P :: Δ) P := .logical (.premise .zero)
  have first := Proof.impElim (run (service := service) (fallback := fallback)
    a i x table log pc labels w shelf ctx xs cs next) h
  have data := PRA.under Q (Proof.conjRight first)
  have live := Proof.impElim (Proof.conjRight data) (Proof.logical (.premise .zero))
  have queued := Proof.impElim (Proof.conjRight (Proof.conjLeft data)) (Proof.logical (.premise .zero))
  apply Proof.impIntro
  apply Proof.impIntro
  apply Proof.impIntro
  have second := combine (PRA.under _ live) (PRA.under _ queued) (Proof.logical (.premise .zero))
  have done := Proof.impElim (run (service := service) (fallback := fallback)
    _ _ _ _ _ _ _ _ _ _ _ _ _) second
  exact .conjIntro (.conjLeft done) (.conjLeft (.conjRight done))

def twiceInPRA (k : Nat) (init : Program 1) (rest service fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (again k init rest service fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact twice _ _ _ _ _ _ _ _ _ _ _ _ _

end Prepare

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
