import TimeTravelZF.BoundaryTableNestedServiceRun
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
variable {dst : Term n}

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

namespace Transfer

def clashInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ((.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
    (.imp (pendingAt k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (.imp (TreeScan.enabled clashRule scanner (.var 6) (.var 2))
        (.imp (.eq (Annotation.left (note (selectedKey (.var 2) (.var 1) (TreeScan.argument (.var 6))))) .zero)
          ((deliveredAt k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 5) (.var 2) (.var 1) (TreeScan.argument (.var 6)) (.var 0)
      (branch (.var 7) (.var 6) (.var 4) (.var 2) (.var 3) (.var 1) (.var 5) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (clash (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def splitInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ((.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
    (.imp (pendingAt k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (.imp (TreeScan.enabled splitRule scanner (.var 6) (.var 2))
        (.imp (.eq (Join.leftAt (.var 6) (.var 4) (.var 3) (.var 2) (.var 1)) .zero)
          (let a := fst (TreeScan.argument (.var 6))
    let b := snd (TreeScan.argument (.var 6))
    (deliveredAt k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 5) (Join.context (.var 2) a b)
      (Join.trees (.var 4) (.var 2) (.var 3) (.var 1) a b) (targetJoin a b) (.var 0) (branch (.var 7) (.var 6) (.var 4) (.var 2) (.var 3) (.var 1) (.var 5) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (split (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

def instantiateInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ((.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
    (.imp (pendingAt k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (.imp (TreeScan.enabled Inst.rule Replace.scanner (.var 6) (.var 2))
        (.imp (.eq (Annotation.left (note (Thin.Instance.keyAt (.var 6) (.var 4) (.var 2) (.var 3) (.var 1)))) .zero)
          (let body₀ := fst (TreeScan.argument (.var 6))
    (deliveredAt k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 5) (Thin.Instance.context (.var 2) body₀)
      (Thin.Instance.trees (.var 6) (.var 4) (.var 2) (.var 3) (.var 1)) (tagTerm 10 body₀) (.var 0) (branch (.var 7) (.var 6) (.var 4) (.var 2) (.var 3) (.var 1) (.var 5) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (instantiate (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

end Transfer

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
