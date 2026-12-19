import TimeTravelZF.BoundaryTableNestedBankSpan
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

namespace BankTrace

namespace Span
open Travel.Birth (boundedEdge)

def downOf (h : Proof Δ (boundedEdge (Prefix.Check.view k b) x w)) :
    Proof Δ (mem (down b) (pair x w)) :=
  changeMem (mapOne .rightCode (Prefix.Check.graphEq .zero k b).symmEq)
    (Proof.conjRight (Proof.conjRight h))

def keep (b q : Term n) (h : Triple Δ k u x w y) :
    Triple Δ k (Merge.output k u b q) x w y where
  first := h.first
  last := h.last
  low := h.low
  hx := Identity.onLeft _ _ h.hx
  hw := Identity.onLeft _ _ h.hw
  hy := Identity.onLeft _ _ h.hy
  roof := (Identity.keep h.hw (fun raw => leftOrdinary _ _ raw)).symmEq.eqTrans h.roof
  left := downOf (Paste.keepEdge .zero b q h.hx h.hw h.left)
  right := downOf (Paste.keepEdge .zero b q h.hw h.hy h.right)

def adjacent (u : Term n) (a : Proof Δ (Internal.lower x (.numeral k)))
    (c : Proof Δ (Internal.lower w (.numeral k))) (e : Proof Δ (.eq w (.unary .succ x))) :
    Proof Δ (.eq (Merge.image k u w) (.unary .succ (Merge.image k u x))) :=
  (shifted (Merge.count u) c).eqTrans ((mapTwo .add (.refl _) e).eqTrans
    ((addSucc _ _).eqTrans (mapOne .succ (shifted _ a).symmEq)))

def copy (u q : Term n) (h : Triple Δ k b x w y) :
    Triple Δ k (Merge.output k u b q) (Merge.image k u x) (Merge.image k u w) (Merge.image k u y) where
  first := adjacent u h.low h.wBound h.first
  last := adjacent u h.wBound h.yBound h.last
  low := fitOfGap (indexEq u h.low).symmEq
  hx := Identity.onRight _ _ h.hx
  hw := Identity.onRight _ _ h.hw
  hy := Identity.onRight _ _ h.hy
  roof := (Identity.copied u q h.hw).symmEq.eqTrans h.roof
  left := downOf (Paste.copyEdge u q (Prefix.Check.edge .zero h.hx h.hw h.left))
  right := downOf (Paste.copyEdge u q (Prefix.Check.edge .zero h.hw h.hy h.right))

def copiedInPRA (k : Nat) : Proof (n := 0) [] (.all (.all (.all (.all (.all (.all
    (.imp (link k (.var 5) (.var 4) (.var 3) (.var 2))
      (support k (Merge.output k (.var 1) (.var 5) (.var 0)) (Merge.image k (.var 1) (.var 2))))))))) ) := by
  repeat apply Proof.allIntro
  apply Proof.impIntro
  exact (copy _ _ (unpack (.logical (.premise .zero)))).recover (.refl _)

end Span

end BankTrace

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
