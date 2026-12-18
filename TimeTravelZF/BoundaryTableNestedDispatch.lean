import TimeTravelZF.BoundaryTableNestedSwitch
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

def run (e : Bool) (k : Nat) (init : Program 1) (rest decide : Program 3) :=
  Carrier.machineAt e k init (commands rest) (updates decide)

def pendingAt (e : Bool) (k : Nat) (init : Program 1) (rest decide : Program 3) (g i : Term n) :=
  Carrier.queueAt e k init (commands rest) (updates decide) g i

def afterPair (e : Bool) (k : Nat) (init : Program 1) (rest decide : Program 3) (g i x : Term n) :=
  let op := Carrier.choose e k (commands rest)
  let plan := Carrier.planAt e k (commands rest) (updates decide)
  let reg := Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback.machine k init plan op g
  tagged 6 (pair (reg (.unary .succ (.unary .succ i))) (pair (reg (.unary .succ i)) x))

def trace (q : Proof Δ (.eq (pendingAt one k init rest decide g i) (tagged 4 x))) :
    let driver := run one k init rest decide
    Proof Δ (.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
      (.conj (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
        (.eq (pendingAt one k init rest decide g (.unary .succ (.unary .succ i)))
          (afterPair one k init rest decide g i x)))) := by
  have mid := (post q).eqTrans (advanceFirst _ _ _ _ _ _)
  exact .conjIntro ((runOutside q).eqTrans (first _ _ _ _ _ _ _))
    (.conjIntro ((runOutside mid).eqTrans (second _ _ _ _ _ _ _))
      ((post mid).eqTrans (advanceSecond _ _ _ _ _ _)))

def before (k : Nat) (e : Bool) (init : Program 1) (rest decide : Program 3) (p i table pc F l R log w xs ctx cs shelf payload : Term n) :=
  let g := SourceBudget.input k p
  let driver := run e k init rest decide
  let src := here k driver g i
  let x := cutCell F ctx l R
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) i g)
    (.conj (.eq (pendingAt e k init rest decide g i) (tagged 4 payload))
    (.conj (Placement.part table pc x)
    (.conj (Ordinary.entry src.board (Travel.Funding.depth x))
    (.conj (covered k p x)
    (.conj (Env.live (width k src.board) (Env.obj w))
    (.conj (WidthScan.valid x (size (Env.obj w)))
    (.conj (active k driver g i table log (size log) w ctx xs cs)
      (Store.holds k (header g).budget table src.log log shelf))))))))

def after (k : Nat) (e : Bool) (init : Program 1) (rest decide : Program 3)
    (p i table pc F l R log w xs ctx ann kids cs shelf x : Term n) :=
  let g := SourceBudget.input k p
  Formula.conj (finished k (run e k init rest decide) p i table pc F l R log w xs ctx ann kids cs shelf)
    (.eq (pendingAt e k init rest decide g (.unary .succ (.unary .succ i)))
      (afterPair e k init rest decide g i x))

def step (ann kids : Term n)
    (args : Proof Δ (before k one init rest decide p i table pc F l R log w xs ctx cs shelf x)) :
    Proof Δ (after k one init rest decide p i table pc F l R log w xs ctx ann kids cs shelf x) := by
  have data := Proof.conjRight args
  have steps := trace (Proof.conjLeft data)
  exact .conjIntro (issue ann kids (.conjIntro (.conjLeft args)
    (.conjIntro (.conjLeft steps) (.conjIntro (.conjLeft (.conjRight steps)) (.conjRight data)))))
    (.conjRight (.conjRight steps))

def cutInPRA (k : Nat) (e : Bool) (init : Program 1) (rest decide : Program 3) : Proof (n := 0) []
    ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (before k e init rest decide (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 2) (.var 1) (.var 0))
      (after k e init rest decide (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (step _ _ (.logical (.premise .zero)))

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
