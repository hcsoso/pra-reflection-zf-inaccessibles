import TimeTravelZF.BoundaryTableNestedActiveWidth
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

open Support.Check.Origin (insertGrades unbind openNeg)

def budgetOf (scope : Proof Δ (Support.Check.Scope.oneArg v (Env.obj w) c))
    (paid : Proof Δ (Internal.lower N (.unary .succ
      (required (.unary TriggerKeys.insertKey (pair j (pair l c))))))) :
    Proof Δ (budget N c) := by
  have eq := Support.Check.Origin.insertKey (Δ := Δ) j l c
  have top := replaceBound (.refl _) (mapOne gradeCode eq) (withinSelf _)
  have parts := Support.Check.Origin.second (Support.Check.Origin.second (unbind top))
  have L := openNeg (Support.Check.Origin.first parts)
  have R := openNeg (Support.Check.Origin.second parts)
  have matrix := Proof.conjRight (Proof.conjRight (insertGrades (withinPrev paid)))
  exact .conjIntro (extendBound paid (incBound (incBound L)))
    (.conjIntro (extendBound paid (incBound (incBound R)))
      (Support.Check.Origin.Weight.credit TriggerKeys.keepFirst (.conjRight scope) matrix))

def entry (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log labels w c y shelf j l : Term n) :=
  let g := SourceBudget.input k a
  let src := Batch.Mixed.now k (Block.policyAt k init rest decide) g i
  Formula.conj (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner
      a i table log shelf labels)
    (.conj (.eq (Block.queued k init rest decide g i) (Block.beginWith k g x p b (Labels.data w c y)))
    (.conj (History.Insertion.allowed k src x)
    (.conj (.eq (Command.pointer src.board) .zero)
    (.conj (Internal.lower (Frame.fuel src.board) (.numeral 3))
    (.conj (.eq src.grade .one)
    (.conj (ChoiceBatch.fresh k (header g).budget p b .zero src.log src.board 0)
    (.conj (Support.Check.Scope.oneArg (width k src.board) (Env.obj w) c)
      (Internal.lower (header g).budget (.unary .succ
        (required (.unary TriggerKeys.insertKey (pair j (pair l c)))))))))))))

def result (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (a i x p b table log pc labels w c y shelf : Term n) :=
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  let src := Batch.Mixed.now k pol g i
  let out := finalLog k pol g i log pc w c src
  Formula.conj (trees k pol g i p b table log pc w c)
    (.conj (Block.finished k init rest decide a i x p b table log pc labels w c (Labels.data w c y))
      (Records.ready k init (Block.tickets k rest) (Block.updatesAt decide) scanner a (Ordinary.bump 4 i)
        table out (padLabels shelf 2) (labelsAfter labels w c)))

def runBlock (pc : Term n)
    (pre : Proof Δ (entry k init rest decide scanner a i x p b table log labels w c y shelf j l)) :
    Proof Δ (result k init rest decide scanner a i x p b table log pc labels w c y shelf) := by
  let g := SourceBudget.input k a
  let pol := Block.policyAt k init rest decide
  have prev := Proof.conjLeft pre
  have h₁ := Proof.conjRight pre
  have h₂ := Proof.conjRight h₁
  have h₃ := Proof.conjRight h₂
  have h₄ := Proof.conjRight h₃
  have h₅ := Proof.conjRight h₄
  have h₆ := Proof.conjRight h₅
  have h₇ := Proof.conjRight h₆
  have fit := Proof.conjLeft h₇
  have paid := budgetOf fit (.conjRight h₇)
  have start : Proof Δ (before k init rest decide a i x p b log labels w c y) :=
    .conjIntro (.conjLeft prev) (.conjIntro (.conjLeft h₁) (.conjIntro (.conjLeft h₂)
      (.conjIntro (.conjLeft h₄) (.conjIntro (.conjLeft h₅) (.conjIntro (.conjLeft h₆)
        (.conjIntro fit (pricesOf paid)))))))
  have law := Records.blockProof (Δ := Δ) k init rest decide scanner a i x p b table log pc labels w c y shelf
  have done := Proof.impElim (Proof.impElim law start) (.conjRight prev)
  have trace := Block.trace (Proof.conjLeft h₁)
  have step := Batch.Mixed.insertStep (.conjLeft (.conjLeft prev)) (.conjLeft (.conjLeft trace)) (.conjLeft h₂)
  have enough := space (src := Batch.Mixed.now k pol g i) (.conjLeft h₃) fit paid
  exact .conjIntro (activate (.conjLeft done) (.conjRight step) enough) done

def runInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (
      .imp (entry k init rest decide scanner (.var 14) (.var 13) (.var 12) (.var 11) (.var 10)
        (.var 9) (.var 8) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
        (result k init rest decide scanner (.var 14) (.var 13) (.var 12) (.var 11) (.var 10)
          (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2)))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (runBlock _ (.logical (.premise .zero)))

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
