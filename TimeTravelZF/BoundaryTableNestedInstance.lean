import TimeTravelZF.BoundaryTableNestedRaise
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

namespace Thin

namespace Instance
open Depth.Color.Checked (diagonal)
open Path.Retain (restoreTree)

def value (w ctx xs z j : Term n) :=
  tagTerm 3 (pair (.binary objectAt w j) (Inputs.pick ctx xs z))

def cert (w ctx xs cs z f j : Term n) :=
  let old := Join.aligned w ctx xs cs z
  let sub := restoreTree f j w z (Inputs.pick ctx xs z) old
  TreeScan.node (Cert.header (tagTerm 10 f) (value w ctx xs z j) w .zero) sub .zero

def pack (old : Proof Δ (valid k N table p b log bound w ctx xs cs))
    (env : Proof Δ (Env.live (width k b) (Env.obj w)))
    (diag : Proof Δ (diagonal (snapshot k p b)))
    (inside : Proof Δ (inRange (Env.obj w) j))
    (hit : Proof Δ (mem ctx z)) (e : Proof Δ (.eq z (Inst.result f j))) :
    Proof Δ (archived k N table p b log bound w (tagTerm 10 f)
      (value w ctx xs z j) (cert w ctx xs cs z f j)) := by
  have self := Depth.Color.Checked.read diag
    (Prefix.Check.live _ (Env.objectBound env j))
  have child := Path.Retain.Binding.restoreValid inside e (Join.align old hit)
  exact Nested.packObject .zero .zero self child

def given (k : Nat) (N table p b log bound w ctx xs cs x : Term n) :=
  Formula.conj (valid k N table p b log bound w ctx xs cs)
    (.conj (Env.live (width k b) (Env.obj w))
    (.conj (diagonal (snapshot k p b))
    (.conj (WidthScan.valid x (size (Env.obj w)))
      (TreeScan.enabled Inst.rule Replace.scanner x ctx))))

def result (k : Nat) (N table p b log bound w ctx xs cs x : Term n) :=
  let f := fst (TreeScan.argument x)
  let j := snd (TreeScan.argument x)
  let z := Exit.premise (lhs x)
  let F := tagTerm 10 f
  Formula.conj (mem ctx (Exit.neg F))
    (valid k N table p b log bound w (TreeScan.push F ctx)
      (TreeScan.push (value w ctx xs z j) xs)
      (TreeScan.push (cert w ctx xs cs z f j) cs))

def instantiate (h : Proof Δ (given k N table p b log bound w ctx xs cs x)) :
    Proof Δ (result k N table p b log bound w ctx xs cs x) := by
  have data := Proof.conjRight h
  have rest := Proof.conjRight data
  have src := Proof.conjRight rest
  have info := Cert.Vault.instFacts (Proof.conjRight src)
  have slots := WidthScan.instanceAtPart (WidthScan.change (Proof.conjLeft info) (.refl _) (Proof.conjLeft src))
  have inside := replaceBound (.refl _) (mapOne .succ (pairFields.right _ _)) slots
  have facts := Proof.conjRight info
  have prem := Proof.conjRight facts
  exact .conjIntro (.conjLeft facts) (Shelf.insert (.conjLeft h)
    (pack (.conjLeft h) (.conjLeft data) (.conjLeft rest) inside (.conjLeft prem) (.conjRight prem)))

def instanceInPRA (k : Nat) : Proof (n := 0) [] (
      (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.imp (given k (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (result k (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (instantiate (.logical (.premise .zero)))

end Instance

end Thin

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
