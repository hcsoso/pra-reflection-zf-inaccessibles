import TimeTravelZF.BoundaryTableNestedDecode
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

def nextData (k : Nat) (driver : Program 3) (g i table pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  let j := Term.unary .succ (.unary .succ i)
  let dst := here k driver g j
  let next := extendedLog k driver g i pc F l log w xs ctx ann kids
  Formula.conj (Inputs.passes (checkCode k (compile k driver)) j g)
    (.conj (Placement.part table (.binary skipLeft pc l) R)
    (.conj (Store.holds k (header g).budget table dst.log next (Travel.snoc shelf cs))
    (.conj (rightState k driver g i table pc F l log w xs ctx ann kids cs)
    (.conj (WidthScan.valid R (size (Env.obj w)))
      (SourceBudget.funds (header g).budget dst.board R)))))

def beforeStep (k : Nat) (e : Bool) (init : Program 1) (rest decide : Program 3)
    (p i table pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  before k e init rest decide p i table pc F l R log w xs ctx cs shelf
    (payload pc F l R log w xs ctx ann kids cs shelf)

def afterStep (k : Nat) (e : Bool) (init : Program 1) (rest decide : Program 3)
    (p i table pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  let g := SourceBudget.input k p
  let driver := run e k init rest decide
  let j := Term.unary .succ (.unary .succ i)
  Formula.conj (.eq (.binary (program k) g (pendingAt e k init rest decide g j))
      (output k driver g i pc F l R log w xs ctx ann kids cs shelf))
    (.conj (covered k p R) (nextData k driver g i table pc F l R log w xs ctx ann kids cs shelf))

def stepProof (args : Proof Δ (beforeStep k one init rest decide p i table pc F l R log w xs ctx ann kids cs shelf)) :
    Proof Δ (afterStep k one init rest decide p i table pc F l R log w xs ctx ann kids cs shelf) := by
  let g := SourceBudget.input k p
  let driver := run one k init rest decide
  let j := Term.unary .succ (.unary .succ i)
  have done := Dispatch.step ann kids args
  have state := Proof.conjLeft (Proof.conjLeft done)
  have site := Proof.conjLeft (Proof.conjRight (Proof.conjRight args))
  have fields := Proof.conjRight state
  have restFields := Proof.conjRight (Proof.conjRight fields)
  have read := evaluate (Δ := Δ) k g (regs k driver g j) (regs k driver g (.unary .succ i))
    pc F l R log w xs ctx ann kids cs shelf
  rw [actual] at read
  exact .conjIntro ((mapTwo (program k) (Proof.refl g) (.conjRight done)).eqTrans read)
    (.conjIntro (.conjRight (.conjRight (.conjLeft done)))
    (.conjIntro (.conjLeft state) (.conjIntro (Placement.cut site).right
    (.conjIntro (.conjLeft fields) (.conjIntro (.conjLeft (.conjRight fields))
    (.conjIntro (.conjLeft restFields) (.conjLeft (.conjRight restFields))))))))

def decodeInPRA (k : Nat) (e : Bool) (init : Program 1) (rest decide : Program 3) : Proof (n := 0) []
    ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .all ( .imp
      (beforeStep k e init rest decide (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (afterStep k e init rest decide (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (stepProof (.logical (.premise .zero)))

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
