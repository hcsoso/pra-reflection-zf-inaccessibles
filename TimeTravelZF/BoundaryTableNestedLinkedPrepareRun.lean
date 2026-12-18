import TimeTravelZF.BoundaryTableNestedLinkedPrepareCode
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

def guard (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w shelf ctx xs cs next : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let s := snapshot k src.log src.board
  Formula.conj (Restart.readyAt k init rest decide scanner a i table pc x log labels w shelf ctx xs cs next)
    (.conj (TreeScan.enabled (Leaf.rule 18 Leaf.insertKeys) scanner x ctx)
    (.conj (Ledger.Physical.aligned s ctx xs cs)
    (.conj (TreeCheck.aligned labels s ctx xs cs)
    (.conj (DiagonalRead.accepts (size (Env.obj w)) (joinCode 2 (firstArg x) (secondArg x)))
    (.conj (Internal.lower (.numeral k) (level k src.board (pt w (firstArg x))))
      (.eq (Block.queued k init rest decide g i)
        (.ternary program g (Batch.Mixed.reg k pol g i) next)))))))

def enter {next : Term n} (old : Proof Δ (guard k init rest decide scanner a i x table log pc labels w shelf ctx xs cs next)) :
    Proof Δ (Selected.entry k init rest decide scanner a i x table log pc labels w
      (pair (keyAt x ctx cs) shelf) shelf ctx xs cs) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let reg := Batch.Mixed.reg k pol g i
  have ready := Proof.conjLeft old
  have site := Proof.conjLeft (Proof.conjRight ready)
  have tail := Proof.conjRight (Proof.conjRight ready)
  have data := Proof.conjRight old
  have en := Proof.conjLeft data
  have logs := Proof.conjRight data
  have fit := Proof.conjRight (Proof.conjRight logs)
  have tick := Proof.conjRight (Proof.conjRight fit)
  have word := tick.eqTrans ((mapThree program (.refl g) (.refl reg) (.conjRight tail)).eqTrans
    (equation g reg pc w xs cs log shelf en))
  have h := Proof.conjRight site
  have live := Proof.conjRight (Proof.conjRight h)
  have width := Proof.conjRight live
  exact .conjIntro (.conjLeft ready) (.conjIntro word (.conjIntro (.conjLeft h)
    (.conjIntro (.conjLeft (.conjRight width)) (.conjIntro (.conjLeft live) (.conjIntro (.conjLeft width)
    (.conjIntro en (.conjIntro (.conjLeft tail) (.conjIntro (.conjLeft logs)
    (.conjIntro (.conjLeft (.conjRight logs)) (.conjIntro (.conjLeft fit) (.conjLeft (.conjRight fit))))))))))))

def law (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x table log pc labels w shelf ctx xs cs next : Term n) :=
  let z := keyAt x ctx cs
  Formula.imp (guard k init rest decide scanner a i x table log pc labels w shelf ctx xs cs next)
    (.conj (returned k init rest decide scanner a i x table log pc labels w
      (pair z shelf) shelf ctx cs)
      (.imp (nonzeroTerm (Annotation.left (note z)))
        (Restart.resumedAt k init rest decide scanner a i x table log pc labels w shelf ctx cs)))

def proof (a i x table log pc labels w shelf ctx xs cs next : Term n) :
    Proof Δ (law k init rest decide scanner a i x table log pc labels w shelf ctx xs cs next) := by
  let P := guard k init rest decide scanner a i x table log pc labels w shelf ctx xs cs next
  have pre : Proof (P :: Δ) P := .logical (.premise .zero)
  exact .impIntro (.impElim (Restart.stepProof a i x table log pc labels w shelf ctx xs cs) (enter pre))

def stepInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (law k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact proof _ _ _ _ _ _ _ _ _ _ _ _ _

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
