import TimeTravelZF.BoundaryTableNestedSourceReturn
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

def reserve (k : Nat) (driver : Program 3) (p i : Term n) :=
  Internal.lower (here k driver (SourceBudget.input k p) i).grade .one

def cutReady (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx ann kids cs shelf : Term n) :=
  Formula.conj (startState k true init rest decide scanner p i table pc x log w xs ctx ann kids cs shelf)
    (.conj (holds k scanner p log) (reserve k (run true k init rest decide) p i))

def cutDone (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx ann kids cs shelf : Term n) :=
  let driver := run true k init rest decide
  let g := SourceBudget.input k p
  Formula.conj (finishState k true init rest decide scanner p i table pc x log w xs ctx ann kids cs shelf)
    (.conj (holds k scanner p (extendedLog k driver g i pc (TreeScan.argument x) (lhs x) log w xs ctx ann kids))
      (reserve k driver p (.unary .succ (.unary .succ i))))

def openCut (args : Proof Δ (cutReady k init rest decide scanner p i table pc x log w xs ctx ann kids cs shelf)) :
    Proof Δ (cutDone k init rest decide scanner p i table pc x log w xs ctx ann kids cs shelf) := by
  have start := Proof.conjLeft args
  have moves := trace (Proof.conjRight (Proof.conjRight start))
  have fuel := Ordinary.live (Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjLeft start))))
  have grade := cutGrade (Proof.conjLeft moves) (Proof.conjLeft (Proof.conjRight moves)) fuel
  have cost := Proof.conjRight args
  exact .conjIntro (execute start) (.conjIntro (commit start (.conjLeft cost))
    (replaceBound grade.symmEq (.refl _) (.conjRight cost)))

def clashReady (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table pc x log w xs ctx cs shelf : Term n) :=
  let driver := run true k init rest decide
  let g := SourceBudget.input k p
  let f := TreeScan.argument x
  Formula.conj (running k driver scanner p i table pc x log w xs ctx cs shelf)
    (.conj (holds k scanner p log)
    (.conj (reserve k driver p i)
    (.conj (TreeScan.enabled clashRule scanner x ctx)
    (.conj (.eq (pendingAt true k init rest decide g i) (Control.callState ctx cs f log shelf))
      (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f))))))))

def clashDone (k : Nat) (init : Program 1) (rest decide scanner : Program 3)
    (p i table x log ctx cs shelf : Term n) :=
  let driver := run true k init rest decide
  let g := SourceBudget.input k p
  let f := TreeScan.argument x
  Formula.conj (returned k driver scanner p i table log ctx cs f shelf)
    (.conj (holds k scanner p log)
    (.conj (reserve k driver p (.unary .succ i))
      (.eq (pendingAt true k init rest decide g (.unary .succ i)) (Control.resumeState k g ctx cs f log shelf))))

def returnClash (args : Proof Δ (clashReady k init rest decide scanner p i table pc x log w xs ctx cs shelf)) :
    Proof Δ (clashDone k init rest decide scanner p i table x log ctx cs shelf) := by
  have activeRow := Proof.conjLeft args
  have a := Proof.conjRight (Proof.conjRight activeRow)
  have b := Proof.conjRight (Proof.conjRight a)
  have rows := Proof.conjRight (Proof.conjRight b)
  have data := Proof.conjRight args
  have enabled := Proof.conjRight (Proof.conjRight data)
  have queue := Proof.conjRight enabled
  have deny := Links.memberBridge (Proof.conjRight (Proof.conjRight (clashElim (Proof.conjLeft enabled))))
  have ready : Proof Δ (Carrier.before true k init (commands rest) (updates decide) scanner
      p i table log w ctx xs cs x shelf) :=
    .conjIntro (.conjLeft enabled) (.conjIntro (.conjLeft rows)
      (.conjIntro (.conjLeft (.conjRight rows)) (.conjIntro (.conjLeft activeRow)
        (.conjIntro (.conjLeft queue) (.conjIntro (.conjRight queue) (.conjLeft (.conjRight data)))))))
  have done := Carrier.verify ready
  have payment := Proof.conjLeft (Proof.conjLeft done)
  have receipt := Proof.conjLeft (Proof.conjRight (Proof.conjLeft payment))
  have step := Proof.conjLeft receipt
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have level := grade.eqTrans (Carrier.valueEq true)
  exact .conjIntro (restore (.conjLeft rows) (.conjLeft data) deny (.conjRight queue) (.conjLeft done))
    (.conjIntro (.conjLeft data) (.conjIntro
      (replaceBound level.symmEq (.refl _) (withinSelf _)) (.conjRight done)))

def cutInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (cutReady k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (cutDone k init rest decide scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (openCut (.logical (.premise .zero)))

def clashInPRA (k : Nat) (init : Program 1) (rest decide scanner : Program 3) :
    Proof (n := 0) [] ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (clashReady k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (clashDone k init rest decide scanner (.var 10) (.var 9) (.var 8) (.var 6) (.var 5) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (returnClash (.logical (.premise .zero)))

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
