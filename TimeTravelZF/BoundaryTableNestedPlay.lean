import TimeTravelZF.BoundaryTableNestedTrace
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

namespace Controller
variable {emit : Program 3}

namespace Block
open Transfer.Dest.Safe (inserted)

def finished (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i x p b table log pc labels w c y : Term n) :=
  let g := SourceBudget.input k a
  let policy := policyAt k init rest decide
  Formula.conj (Batch.Mixed.finishedAt k policy g i p b (.numeral 12))
    (.conj (inserted k policy g i p b table log pc labels w c)
      (.eq (queued k init rest decide g (Ordinary.bump 4 i)) (endWith k policy g i x p b y)))

def statement (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i x p b table log pc labels w c y : Term n) :=
  let g := SourceBudget.input k a
  let policy := policyAt k init rest decide
  let src := Batch.Mixed.now k policy g i
  Formula.imp (.eq (queued k init rest decide g i) (beginWith k g x p b y))
    (.imp (Batch.Mixed.inputsAt k policy g i x p b)
    (.imp (Support.Check.Scope.oneArg (width k src.board) (Env.obj w) c)
    (.imp (prices (header g).budget c)
    (.imp (.eq (size labels) (size src.log))
    (.imp (Transfer.Dest.Safe.valid k (header g).budget src.log src.board labels log)
      (finished k init rest decide a i x p b table log pc labels w c y))))))

def proof (k : Nat) (init : Program 1) (rest decide : Program 3)
    (a i x p b table log pc labels w c y : Term n) :
    Proof Δ (statement k init rest decide a i x p b table log pc labels w c y) := by
  let g := SourceBudget.input k a
  let policy := policyAt k init rest decide
  let Q := Formula.eq (queued k init rest decide g i) (beginWith k g x p b y)
  let I := Batch.Mixed.inputsAt k policy g i x p b
  have start : Proof (I :: Q :: Δ) Q := .logical (.premise (.succ .zero))
  have old : Proof (I :: Q :: Δ) I := .logical (.premise .zero)
  have seq := trace start
  have req := Proof.conjLeft seq
  have run := Batch.Mixed.repeatAt old req (Batch.Mixed.sourceFloor k a)
  have step := Batch.Mixed.insertStep (.conjLeft old) (.conjLeft req) (.conjLeft (.conjRight old))
  have last := Proof.conjRight run
  have post : Proof (I :: Q :: Δ) (Batch.Mixed.post k policy g i p b) :=
    .conjIntro (.conjLeft run) (.conjIntro (.conjLeft last) (.conjLeft (.conjRight last)))
  refine .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro ?_)))))
  refine .conjIntro (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ run))))
    (.conjIntro ?_ (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (.conjRight seq))))))
  exact Transfer.Dest.Safe.insert table pc
    (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (.conjRight step)))))
    (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ post))))
    (PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (.conjLeft (.conjRight (.conjRight old)))))))
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def playInPRA (k : Nat) (init : Program 1) (rest decide : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
      (statement k init rest decide (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6)
        (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact proof k init rest decide _ _ _ _ _ _ _ _ _ _ _ _

end Block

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
